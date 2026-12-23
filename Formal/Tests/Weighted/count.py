"""Count the C++ calls to kings and affordable king tuples before officer subsets.
Run in this directory, passing the original Cpp/src directory to Python.
Use --guards to run the slower measurement after the C++ early king guards too.
No candidate generation result is trusted by the Lean proofs.
"""
import pathlib,sys,subprocess,tempfile
src=pathlib.Path(sys.argv[1]).resolve()
guards='--guards' in sys.argv
s=(src/'enumerate.cpp').read_text()
if guards:
    i=s.index('   stats[2]++;',s.index('void kings('))
    j=s.index('int indexx=0;',i)
    s=s[:i]+'''   }else{
    if(cnt(own&~high)>w)continue;
    int cap=cnt(caps&~high);
    if(miss+drops+cap-w>budget)continue;
    if(drops+nearby+cap+cnt(caps&mid&~cheap)>budget+2*w)continue;
   }
   stats[2]++;
   stats[3]+=starts[c][k][min(7,w)].size();
  }
 }
}
'''+s[j:]
else:
    i=s.index('void kings(')
    j=s.index('int indexx=0;',i)
    s=s[:i]+'''U usable[3];
void kings(U p,int miss,int wp,int drops,int nearby){
 stats[0]++;
 for(int c=0;c<3;c++)stats[1]+=cnt(usable[c]&~p);
}
'''+s[j:]
    s=s.replace('print=true;', '''print=true;
 for(int c=0;c<3;c++)for(int k=0;k<64;k++)if(pcmin+(c!=0)+d[K][orig[c][4]][k]<=9)usable[c]|=bit(k);''')
s=s.replace('return !cout;', 'cout << pcmin << " " << supplement << " " << stats[0] << " " << stats[1] << " " << stats[2] << " " << stats[3] << endl; return !cout;')
with tempfile.TemporaryDirectory() as dir:
    probe=pathlib.Path(dir)/'probe.cpp'
    exe=pathlib.Path(dir)/'probe'
    probe.write_text(s)
    subprocess.run(['g++','-O3','-std=c++20','-I',str(src),str(probe),'-o',str(exe)],check=True)
    for budget in range(10):
        for supplement in '01':
            subprocess.run([str(exe),str(budget),supplement],check=True)
