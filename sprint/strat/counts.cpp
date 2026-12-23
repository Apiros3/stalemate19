// Profiling only. SlotTable.lean exports the choices and State.next increments.
// This executable does not enumerate officers, construct rows or check proofs.
#include <array>
#include <vector>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <cstdint>
#include <cassert>
#include <algorithm>
using namespace std;
using U = uint64_t;
constexpr int sampleSize=2048;
struct Edge { int code,rem,prom,miss,fee,saved; U pos; };
vector<Edge> opts[2][8][10][2];
vector<U> modes;
int supp, budget;
mt19937_64 gen(2948217);
using Row=array<int,8>;
struct Counts {
 U prefix[9]{}, vectors{}, promo{}, full{}, noDelta{}, mode[3]{};
 Row row{}, sample[2][sampleSize]{};
 void walk(int i,int rem,int pr,int miss,int spent,int saved,U used) {
   if (miss>9 || spent>9) return;
   ++prefix[i];
   if(i==8) {
     if(rem) return;
     ++full;
     if(supp && spent==saved){++noDelta;return;}
     ++vectors;
     promo+=pr;
     for(size_t m=0;m<modes.size();m++) mode[m]+=__builtin_popcountll(modes[m]&~used);
     assert(pr ==0 || pr==1); U n=pr ? promo : vectors-promo; U k = n<=sampleSize ? n-1 : uniform_int_distribution<U>(0,n-1)(gen);
     if(k<sampleSize) sample[pr][k]=row;
     return;
   }
   for(const auto& e : opts[supp][i][rem][pr]) {
     if(used&e.pos) continue;
     row[i]=e.code;
     walk(i+1,e.rem,e.prom,miss+e.miss,spent+e.fee,saved+e.saved,used|e.pos);
   }
 }
};
int main() {
 ofstream sample("sample.txt");
 string tag;
 cout<<"batch,supp,points,prefix1,prefix2,prefix3,prefix4,prefix5,prefix6,prefix7,prefix8,preDifference,vectors,promo,uncastled,shortCastle,longCastle,kingTests\n";
 int bid=0;
 while(cin>>tag) {
   if(tag=="opts") {
     int s,i,r,p,num;
     cin>>s>>i>>r>>p>>num;
     auto& v=opts[s][i][r][p];
     while(num--){
       Edge e; int t;
       cin>>e.code>>e.rem>>e.prom>>e.miss>>e.fee>>e.saved>>t;
       assert(t>=0 && t<=64);
       e.pos=t==64?0:1ull<<t;
       v.push_back(e);
     }
   } else {
     assert(tag=="batch");
     int num; cin>>supp>>budget>>num;
     assert(num==3);
     modes.clear();
     while(num--) {
       int count;cin>>count; U mask=0;
       while(count--){
         int s;cin>>s;
         assert(s>=0&&s<64&&!(mask>>s&1));
         mask|=1ull<<s;
       }
       modes.push_back(mask);
     }
     Counts st;
     st.walk(0,budget,0,0,0,0,0);
     assert(st.full==st.vectors+st.noDelta);
     cout<<bid<<','<<supp<<','<<budget;
     for(int j=1;j<=8;j++)cout<<','<<st.prefix[j];
     cout<<','<<st.full<<','<<st.vectors<<','<<st.promo;
     U tests=0;
     for(auto x:st.mode){cout<<','<<x;tests+=x;}
     cout<<','<<tests<<endl;
     for(int pr=0;pr<2;pr++) for(U idx=0;idx<min<U>(sampleSize,pr ? st.promo : st.vectors-st.promo);idx++){
        sample<<bid+19*pr;
        for(int x:st.sample[pr][idx]) sample<<" "<<x;
        sample<<"\n";
     }
     bid++;
   }
 }
 assert(bid==19);
}
