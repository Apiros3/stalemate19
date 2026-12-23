"""Read the dual prices, walls and death tables of the unmodified search algorithm."""
from pathlib import Path
import os,sys,subprocess as sp,tempfile
def collect(src,rows,builder=None):
    prog=(src/'search.cpp').read_text()
    header=(src/'potential.h').read_text()
    assert header.count('  base=0;')==1
    header=header.replace('struct Potential{','struct Potential{\n int report[16] = {};')
    header=header.replace('  base=0;','  for(int a=1;a<=n;a++)report[a-1]=u[a];\n  base=0;')
    prog=prog.replace('#include "potential.h"',header)
    report=r"""
int main(){
 using namespace E;
 init();int n,tar[16],cm,spare,base,more,used; U pins,bl;
 while(cin>>n){
  for(int &x:tar) if(!(cin>>x))return 2;
  if(!(cin>>cm>>spare>>pins>>bl>>base>>more>>used))return 2;
  Solver s{};
  s.setup(tar,cm,pins,bl);
  s.pot.build(s.target,s.kind,s.nreq,s.groups,s.castle,spare);
  if(s.pot.base==9999)return 3;
  cout<<n; for(int x:tar)cout<<" "<<x;
  cout<<" "<<cm<<" "<<spare<<" "<<pins<<" "<<bl<<" "<<base<<" "<<more<<" "<<used;
  cout<<" "<<s.pot.base;
  for(auto &t:s.pot.val)for(int x:t)cout<<" "<<x;
  cout<<" "<<s.pot.fixed;
  for(int x:s.pot.cost)cout<<" "<<x;
  cout<<" "<<s.nreq<<" "<<s.pot.n;
  for(int x:s.pot.report)cout<<" "<<x;
  cout<<"\n";
 }
}
"""
    with tempfile.TemporaryDirectory(dir=Path.cwd()) as tmp:
        out=Path(tmp)
        cp=out/'capture.cpp'; exe=out/'capture'
        cp.write_text('#define INCLUDED\n'+prog+report)
        sp.run(['g++','-std=c++20','-O3','-msse4.2','-I',src,cp,'-o',exe],check=True)
        if builder is not None:
            import shutil
            shutil.copy2(exe,builder)
            return
        return sp.check_output([exe],input=rows)
if __name__=='__main__':
    sys.stdout.buffer.write(collect(Path(sys.argv[1]),sys.stdin.buffer.read()))
