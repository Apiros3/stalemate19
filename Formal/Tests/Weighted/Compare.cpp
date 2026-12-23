// Compare all twenty capture-price columns in the audited calling domain
// with unmodified mob/capture.h. First field is the parity window 17 or 18.
#include <iostream>
#include <cstring>
#include "mob/capture.h"
#include "deaths.h"
using namespace std;
int main(){
  int n;
  while (cin>>n) {
    uint64_t columns[23]{};
    int d[16],missing=0; uint64_t fixed=0;
    cout << n;
    for(int j=0;j<23;j++) {
      long long raw; if (!(cin>>raw)) return 4;
      cout<<' '<<raw;
      if(j<16)d[j]=raw;
      if(j>=16)columns[j]=raw;
    }
    int spare=columns[17];
    for(int i=0;i<16;i++) {
      missing+=d[i]<0;
      if(d[i]>=64)d[i]=-1;
      if(d[i]==i&&(i>=8||(spare<2&&i!=0&&i!=4&&i!=7)))fixed|=1ull<<i;
    }
    uint8_t costs[64]; int paid=deaths(d,columns[16],spare,costs);
    int cap=2*(9-missing)+spare-paid-int(columns[20]);
    if(cap<0||cap>27)return 5;
    cout << ' ' << cap << ' ' << paid;
    for(int i=0;i<64;i++)cout<<' '<<unsigned(costs[i])<<' '<<((fixed>>i)&1);
    mobdeath::Metric m; m.init(cap,costs,fixed);
    for(int i=0;i<64;i++)for(int j=0;j<20;j++)cout<<' '<<min(cap+1,m.price[i][j]);
    cout<<'\n';
  }
}
