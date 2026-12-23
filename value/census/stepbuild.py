"""Use ld --wrap on a standalone profiler only, never a proof build.
The counters report elapsed process CPU microseconds, inclusive of child calls.
"""
from pathlib import Path
import sys,subprocess as sp,re
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent.parent/'scale'))
from build import expand,out,env
def run(cmd):sp.run(cmd,env=env,cwd=here,check=True)
n='StepProfile'
run(['lean','-j1','-s','131072','-DwarningAsError=true','-c',n+'.c',n+'.lean'])
funcs=['Joint_kingStep','Gate_bank','Gate_fastCommon','Gate_active','Seed_entries','scanWalk','Run_offer',
    'Run_endpos','Run_plans','Proposal_accept','Plain_test','Post_Check_fourTests','Post_Match_Scan_test',
    'Cpp_Victim_Exec_bfs','Cpp_Survivor_run','Run_check','Run_size','Run_save']
raw='\n'.join((out/(x+'.c')).read_text() for x in ['ScanCombined','ScanFees','ScanKing','ScanRows','ScanStream'])+(here/(n+'.c')).read_text()
symbols=['l_Chess_'+('' if s.startswith(('Cpp_','Post_')) else 'Generator_Scan_')+s for s in funcs]
body=['''#include <lean/lean.h>
extern long clock(void);
extern int printf(const char*,...);
extern int fflush(void*);
static long count[100],elapsed[100],last;
static void emit(long stamp){
 printf("cpu_us %ld",stamp);
''']
for i,f in enumerate(funcs):body.append(f'if(count[{i}])printf(" {f}:%ld/%ld",count[{i}],elapsed[{i}]);')
body+=['printf("\\n"); fflush(0);last=stamp;}']
for i,s in enumerate(symbols):
    m=re.search(r'^(lean_object\*|uint8_t) '+s+r'\(([^)]+)\);$',raw,re.M)
    if not m: raise ValueError(s)
    ret,decl=m.groups()
    args=', '.join(p+' x'+str(j) for j,p in enumerate(decl.split(', ')))
    call=', '.join('x'+str(j) for j,p in enumerate(decl.split(', ')))
    body.append(f'''{ret} __real_{s}({args});
{ret} __wrap_{s}({args}){{
 long a=clock();
 ++count[{i}];
 if(a-last>3000000)emit(a);
 {ret} result=__real_{s}({call});
 long b=clock(); elapsed[{i}]+=b-a;
 if({i}==0 || b-last>3000000) emit(b);
 return result;
}}''')
(here/'times.c').write_text('\n'.join(body)+'\n')
run(['leanc','-O3','-DNDEBUG','-fno-semantic-interposition','-o',n,n+'.c','times.c',
     *[out/(m+'.o') for m in sorted(expand(['ScanSplit']))],*['-Wl,--wrap='+s for s in symbols]])
