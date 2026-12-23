// Read the uncompressed per-origin and per-home terms exported by Lean.
// Compare each mask separately, using the source Path::get method unchanged.
#include <bits/stdc++.h>
#include "mob/strong.h"
#include "mob/light.h"
#include "mob/matching.h"
using namespace std;
using namespace mobcover;
int main(){
 int id, pos, lo, dist, seen=0;
 // Original identity number in matching.h for each mirrored origin index.
 constexpr int tag[]={1,5,3,0,7,4,6,2,8,9,10,11,12,13,14,15};
 unsigned long long examined=0;
 while(cin>>id>>pos>>lo>>dist){
  if(id*64+pos!=seen++ || id<0 || id>=16 || pos<0 || pos>=64) return 2;
  int m=tag[id],k=Tables::type[m],start=Tables::home[m];
  if((id^56)!=start || lo!=db.low[pos])return 3;
  int real=tables.dist[k][start][pos];
  if(m==1)real=min<int>(real,tables.dist[R][59][pos]);
  if(m==2)real=min<int>(real,tables.dist[R][61][pos]);
  if(m==7)for(int x:{58,62})real=min<int>(real,tables.dist[K][x][pos]);
  bool valid=k!=P||(pos>=8&&pos<56);
  if(valid && real!=min(50,dist)){
   cerr<<"Matching discrepancy "<<id<<" "<<pos<<" C++ "<<real<<" Lean "<<dist<<"\n";return 4;
  }
  for(bool strong:{true,false}){
   int base,via[16],best[65536];
   if(!(cin>>base))return 5;
   for(auto &v:via)if(!(cin>>v))return 5;
   best[0]=1000;
   for(unsigned mask=0;mask<65536;++mask){
    if(mask)best[mask]=min(best[mask&(mask-1)],via[__builtin_ctz(mask)]);
    int j=pos<16&&((mask>>pos)&1);
    int expected=(base>18||!valid)?100:min(base,best[mask]+1-j);
    int got=strong?mobstrong::metric.path[pos][m].get(mask,j):moblight::metric.path[pos][m].get(mask,j);
    if(expected!=got){
      cerr<<"Path discrepancy "<<strong<<" "<<id<<" "<<pos<<" "<<mask<<" C++ "<<got<<" Lean "<<expected<<"\n";return 6;
    }
    ++examined;
   }
  }
 }
 if(seen!=1024||examined!=134217728)return 7;
 cout<<"All "<<examined<<" strong/light comparisons passed. Checked all 64 cheap-square prices and all 896 admissible ordinary matching distances.\n";
}
