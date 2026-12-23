#define INCLUDED
#include "search.cpp"
// One independently restartable comparison for each promotion choice.
int main(){
  using namespace E;
  init();
  int n,tar[16],cm,spare,base,more,used;
  U pins,bl;
  while(std::cin>>n){
    for(int &x:tar) if(!(std::cin>>x))return 2;
    if(!(std::cin>>cm>>spare>>pins>>bl>>base>>more>>used))return 2;
    auto test=[&](){
      Solver s{};
      s.setup(tar,cm,pins,bl);
      s.extra=spare-used;s.spareAll=spare;
      bool ok=s.run(n);
      std::cout<<n;
      for(int x:tar)std::cout<<" "<<x;
      std::cout<<" "<<cm<<" "<<spare<<" "<<pins<<" "<<bl<<" "<<base<<" "<<more<<" "<<used;
      std::cout<<" "<<s.pot.base;
      for(auto &t:s.pot.val)for(int x:t)std::cout<<" "<<(s.pot.base==9999?0:x);
      std::cout<<" "<<ok<<" "<<s.nodes<<"\n";
      return ok;
    };
    if(!test())for(int i=8;i<16;i++)if(tar[i]>=64&&tar[i]<128){tar[i]+=192;test();break;}
  }
}
