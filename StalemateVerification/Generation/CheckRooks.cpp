#include <bits/stdc++.h>
#include "mob/capture.h"
#include "deaths.h"
using namespace std; using namespace mobcover;
int main(){
 int d[16],cm,w,dp,nearby,u,idx=0,bad=0;
 U p,b;
 while(cin>>d[0]){
  idx++; for(int i=1;i<16;++i)cin>>d[i];
  cin>>cm>>w>>p>>b>>dp>>nearby>>u;
  int h=0;U fixed=0;
  for(int i=0;i<16;++i){
   if(d[i]<0)h++;if(d[i]>=64)d[i]=-1;
   if(d[i]==i&&(i>=8||(w<2&&i!=0&&i!=4&&i!=7)))fixed|=bit(i);
  }
  uint8_t costs[64];int paid=deaths(d,cm,w,costs);
  int cap=2*(9-h)+w-paid-dp;
  mobdeath::Metric m;
  m.init(cap,costs,fixed);
  bool mismatch=false;
  for(int c:{1,2,17}){
    for(auto [a,t]:{pair(56,59),pair(63,61)}){
      int from=m.price[a][c],to=m.price[t][c];
      if(from<to){
        if((a==56&&c==1)||(a==63&&c==2)) return 3;
        if(bad<2)cout<<idx<<" "<<c<<" "<<a<<" "<<t<<" "<<from<<" "<<to<<" cap "<<cap<<"\n";
        mismatch=true;
      }
    }
  }
  bad+=mismatch;
 }
 cout<<bad<<"/"<<idx<<"\n";
}
