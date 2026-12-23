#define INCLUDED
#include "search.cpp"
using namespace E;
uint64_t perft(const Board&b,int c,int n){
 if(!n)return 1;
 uint64_t tot=0;
 b.gen(c,[&](Move m){
   Board p=b;
   p.make(m);
   if(!p.check(c))tot+=perft(p,c^1,n-1);
   return false;
 });
 return tot;
}
int main(){
 init();
 Board b;
 const uint64_t expected[]={1,20,400,8902,197281,4865609};
 for(int n=0;n<=5;n++)if(perft(b,0,n)!=expected[n])return 1;
 int side=0;
 for(string u : {"e2e3","a7a5","d1h5","a8a6","h5a5","h7h5","a5c7","a6h6",
                 "h2h4","f7f6","c7d7","e8f7","d7b7","d8d3","b7b8","d3h7",
                 "b8c8","f7g6","c8e6"}){
   bool ok=b.gen(side,[&](Move m){
    if(name(b.pos[m.id])+name(m.to)!=u)return false;
    Board p=b;
    p.make(m);
    if(p.check(side))return false;
    b=p;
    return true;
   });
   if(!ok)return 2;
   side^=1;
 }
 if(side!=1||b.check(1)||b.canmove(1))return 3;
 cout<<"Move counts through depth 5 and Loyd's 19-ply stalemate verified.\n";
}
