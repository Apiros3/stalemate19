// Drive the original C++ DFS with the same 414 inputs as the Lean benchmark.
// Exclude preparation and parsing from both clocks. Each line is a complete
// solver call (the cutoff and the restarted pass have their own lines).
#define INCLUDED
#include "search.cpp"
int main(){
 using namespace E;
 ios::sync_with_stdio(false); cin.tie(nullptr); init();
 int n, row, memo, retry;
 long long prev=0;
 while(cin>>n>>row>>memo>>retry){
   int tar[16]; for(auto &x:tar)cin>>x;
   int cm,spare,base,more,used; U pins,bl;
   cin>>cm>>spare>>pins>>bl>>base>>more>>used;
   Solver s{};
   s.extra=spare-used; s.spareAll=spare; s.useMemo=memo;
   if(n==18&&!memo)s.limit=1500000;
   s.setup(tar,cm,pins,bl);
   long long prior=retry?prev:0;
   s.nodes=prior;
   cin>>s.pot.base;
   for(auto &t:s.pot.val)for(int &x:t) cin>>x;
   int ans; long long nodes;
   if(!(cin>>ans>>nodes))return 2;
   auto t=chrono::steady_clock::now();
   bool win=s.run(n);
   auto dt=chrono::duration_cast<chrono::nanoseconds>(chrono::steady_clock::now()-t).count();
   int status=s.aborted?2:int(win);prev=s.nodes;
   cout<<n<<" "<<row<<" "<<memo<<" "<<retry<<" "<<status<<" "<<prev-prior<<" 0 "<<dt<<endl;
   if(status!=ans || nodes!=prev-prior)return 3;
 }
}
