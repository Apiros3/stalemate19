#define INCLUDED
#include "search.cpp"
// Instrument the two passes. There are no changes to the solver.
int main(int argc,char**argv) {
 using namespace E;
 ios::sync_with_stdio(false);cin.tie(nullptr);
 init(); int n,row,tar[16];
 bool exportTables = argc>1;
 while(cin>>n>>row){
  for(int i=0;i<16;i++) if(!(cin>>tar[i]))return 2;
  int cm,spare,base,more,used;
  U pins,bl;
  if(!(cin>>cm>>spare>>pins>>bl>>base>>more>>used))return 2;
  auto start=clock();
  for(int pass=0;pass<2;++pass) {
    Solver s{};
    s.extra=spare-used;s.spareAll=spare;s.useMemo=pass;
    if(n==18&&!pass)s.limit=1500000;
    auto test=[&](int label) {
      s.setup(tar,cm,pins,bl);
      auto prior=s.nodes;
      bool ok=s.run(n);
      if(exportTables) {
        cout<<n<<" "<<row<<" "<<pass<<" "<<label;
        for(int x:tar)cout<<" "<<x;
        cout<<" "<<cm<<" "<<spare<<" "<<pins<<" "<<bl<<" "<<base<<" "<<more<<" "<<used<<" "<<s.pot.base;
        for(auto &t:s.pot.val)for(int x:t)cout<<" "<<(s.pot.base==9999?0:x);
        cout<<" "<<(s.aborted?2:int(ok))<<" "<<s.nodes-prior<<"\n";
      }
      return ok;
    };
    bool yes=test(0);
    if(!yes)for(int i=8;i<16;i++)if(tar[i]>=64&&tar[i]<128){
      tar[i]+=192; yes=test(1);tar[i]-=192;break;
    }
    if(s.aborted) continue;
    if(!exportTables)cout<<n<<" "<<row<<" "<<pass<<" "<<yes<<" "<<s.nodes<<" "<<(clock()-start)<<"\n";
    break;
  }
  if(exportTables)cout.flush();
 }
}
