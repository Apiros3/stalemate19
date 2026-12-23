#include <bits/stdc++.h>
#include "mob/matching.h"
#include "deaths.h"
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
    
  }
  row>>c>>w>>pins>>b>>dp>>near>>used;
  int h=__builtin_popcountll(H);
  if(c==1&&d[7]<0)H|=32;
  if(c==2&&d[0]<0)H|=8;
  total++;
  mobmatch::Solver solver;
  if(solver.run(d,c,w,w-used,pins,b,dp,near,budget)){
    cout<<line<<"\n"; n++;
  }
 }
 cerr<<total<<" -> "<<n<<" : "<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
