#include <bits/stdc++.h>
#include "mob/strong.h"
#include "deaths.h"
#include "mob/light.h"
#include "mob/capture.h"
using namespace std;
using U=uint64_t;
int main(int argc,char**argv){
 int budget=(atoi(argv[1])+1)/2;
 string line;
 long long n=0,total=0;
 while(getline(cin,line)){
  istringstream row(line);
  int d[16],c,w,dp,near,used;
  U occ=0,H=0,pins,b;
  for(int i=0;i<16;i++){
    row>>d[i];if(d[i]<0)H|=U(1)<<i;else occ|=U(1)<<(d[i]&63);
    if(d[i]>=64)d[i]=-1;
  }
  row>>c>>w>>pins>>b>>dp>>near>>used;
  int h=__builtin_popcountll(H);
  if(c==1&&d[7]<0)H|=32;
  if(c==2&&d[0]<0)H|=8;
  total++;
  // The input budget for the stalemated side is nine. With odd parity
  // that side has made only eight moves at the latest possible finish.
  w-=18-atoi(argv[1]); if(w<used)continue;
  if(strong(d[4],occ,pins,b,budget-dp-near,H,max(0,h-w+used-near),dp)){
    if (!light(d[4],occ,pins,b,budget-dp,H,max(0,h-w+used),dp))continue;
    uint8_t costs[64];int paid=deaths(d,c,w,costs);
    U fixed=0;for(int i=0;i<16;i++)if(d[i]==i&&(i>=8||(w<2&&i!=0&&i!=4&&i!=7)))fixed|=U(1)<<i;
    if(!captureCover(d[4],occ,pins,b,2*(budget-h)+w-paid-dp,costs,fixed,dp>0))continue;
    if(atoi(argv[1])==17){
     stringstream linein(line);string item;
     for(int i=0;i<17;i++){linein>>item;cout<<item<<" ";}
     cout<<w<<" "<<pins<<" "<<b<<" "<<dp<<" "<<near<<" "<<used<<"\n";
    }else cout<<line<<"\n"; 
    n++;
  }
 }
 cerr<<total<<" -> "<<n<<" : "<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
