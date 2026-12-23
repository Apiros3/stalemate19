// Weighted shortest paths for attacker pieces, relaxing occlusion by movable men.
struct Potential{
 static constexpr int A=1,D=2,F=2,Max=62;
 int price[18][6][64],val[6][64],n,base;
 int cost[64]; U fixed;
 void task(U targets,int kind,bool offer=false){
  auto &p=price[n++];
  U bucket[Max+10][6]={};
  for(int t=0;t<6;t++)if((kind<0||t==kind||t==Q)&&(!offer||t!=K))bucket[0][t]=targets&~fixed;
  memset(p,0x20,sizeof p);
  U done[6]={};
  for(int z=0;z<=Max;z++){
   for(int t=0;t<6;t++){
    U q=bucket[z][t]&~done[t]&~fixed;
    done[t]|=q;
    EACH(x,q){
     p[t][x]=z;
     if(t==P)continue;
     const int u=z+A+D*min(F,cost[x]);
     U r=0;
     if(t==R||t==Q)r|=mobcover::db.slide[x][0].get(fixed);
     if(t==B||t==Q)r|=mobcover::db.slide[x][1].get(fixed);
     if(t==K){
       r|=go[0][K][x];if(x==58||x==62)bucket[z+A+D*F][K]|=sq(60);
     }
     if(t==N)r|=go[0][N][x];
     bucket[u][t]|=r;
     if(t!=K&&x<8)bucket[z][P]|=sq(x);
    }
    if(t==R){
     if(q&sq(59))bucket[z][R]|=sq(56);
     if(q&sq(61))bucket[z][R]|=sq(63);
     U nn=bucket[z][R]&~done[R]&~fixed;
     if(nn)t--;
    }
    if(t==P){
     EACH(j,q&0x0000ffffffffffffULL){
      bucket[z+A+D*F][P]|=sq(j+8);
      if(row(j)==4&&!(fixed&sq(j+8)))bucket[z+A+D*F][P]|=sq(j+16);
      if(cost[j]<=9&&z+A+D*cost[j]<=Max)bucket[z+A+D*cost[j]][P]|=take[0][j];
     }
    }
   }
  }
 }
 int from(int i,int j){return min(Max,price[i-1][j>=9?P:tp[j-1]][(j-1)^56]);}
 void build(int *target,int *kind,int count,auto*groups,int cm,int spare){
  n=0;
  int dest[16];fixed=0;
  for(int i=0;i<16;i++){
   dest[i]=(i>=8&&kind[i]!=P)?-1:target[i];
   if(dest[i]==i&&(i>=8||(spare<2&&i!=4&&i!=0&&i!=7)))fixed|=sq(i);
  }
  uint8_t death[64];int paid=deaths(dest,cm,spare,death);
  if(paid>spare){base=9999;return;}
  for(int i=0;i<64;i++)cost[i]=death[i];
  for(int i=0;i<count;i++)task(groups[i].opt,groups[i].kind);
  for(int i=8;i<16;i++)if(target[i]>=0&&kind[i]==P){
    int f=i-8,g=col(target[i]),r=row(target[i]),dir=g>f?1:-1;
    for(int j=f;j!=g&&n<16;){
      j+=dir;
      U u=0;
      for(int y=2+abs(j-f)-1;y<=r-abs(g-j);y++){
        u|=sq(8*y+j);
        if(y==5)u|=sq(32+j);
      }
      task(u,-1,true);
    }
  }
  int u[18]={},v[18]={},way[18]={},match[18]={};
  for(int i=1;i<=n;i++){
   match[0]=i;int j=0,minv[17];fill(minv,minv+17,10000);bool used[17]={};
   do{
     used[j]=true; int h=match[j],delta=100000,q=0;
     for(int k=1;k<=16;k++)if(!used[k]){
       int z=from(h,k)-u[h]-v[k];
       if(z<minv[k])minv[k]=z,way[k]=j;
       if(minv[k]<delta)delta=minv[k],q=k;
     }
     for(int k=0;k<=16;k++)if(used[k])u[match[k]]+=delta,v[k]-=delta;else minv[k]-=delta;
     j=q;
   }while(match[j]);
   while(j){int k=way[j];match[j]=match[k];j=k;}
  }
  base=0;
  for(int i=1;i<=n;i++)base+=u[i];
  memset(val,0,sizeof val);
  for(int t=0;t<6;t++)for(int i=0;i<n;i++)
    for(int j=0;j<64;j++)val[t][j]=max(val[t][j],u[i+1]-price[i][t][j]);
  for(int j=1;j<=16;j++)base-=val[j>=9?P:tp[j-1]][(j-1)^56];
 }
};
