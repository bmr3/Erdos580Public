// Independent marked-core profile reference with explicit per-branch geometry caps.
// Uses only the previously audited geometry header; no original profile code.
// The positive conclusion is a sufficient exclusion, not exact host infeasibility.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <memory>
#include <numeric>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#ifndef ORDER
#define ORDER 17
#endif
#if ORDER == 14
#include "geom14_cpp.h"
#elif ORDER == 15
#include "geom15_cpp.h"
#elif ORDER == 16
#include "geom16_cpp.h"
#elif ORDER == 17
#include "geom17_cpp.h"
#else
#error unsupported order
#endif
using U=uint32_t;
using W=uint64_t;
constexpr int K=ORDER, SIZE=1<<K;
constexpr U ALL=SIZE-1;
using Bits=std::bitset<SIZE>;
int pc(U x){return __builtin_popcount(x);}
int id(U x){return __builtin_ctz(x);}
struct Goal{int x,y;};
struct Claim{int m,u,e;std::vector<Goal> goals;bool excluded=false;bool two_survives=false;};
struct Ref{
 int c,f,q;std::array<int,3> caps;U cm,iso;bool unconditioned;std::vector<U> tree;std::vector<int> mark;std::array<U,K> host{};
 struct Tables {
   std::array<Bits,K> lower;
   std::array<std::array<std::unique_ptr<Bits>,K+1>,K+1> classes;
   Tables(int c){
     U cm=(1u<<c)-1;
     for(int j=0;j<K;j++)for(U m=0;m<SIZE;m++)if(!(m>>j&1))lower[j].set(m);
     for(int a=0;a<=c;a++)for(int b=0;b<=K-c;b++)classes[a][b]=std::make_unique<Bits>();
     for(U m=0;m<SIZE;m++)classes[pc(m&cm)][pc(m&~cm)]->set(m);
   }
 };
 static const Tables& tables(int c){
   static std::array<std::unique_ptr<Tables>,K+1> cache;
   assert(3<=c&&c<=K);
   if(!cache[c])cache[c]=std::make_unique<Tables>(c);
   return *cache[c];
 }
 const Tables& tt;
 Bits single;
 std::unordered_map<U,std::unique_ptr<Bits>> pairrows;
 std::unordered_set<W> embeddings;
 std::array<int,K> mp{};
 int maxdegree, v0,v1;std::vector<int> order;std::array<U,K> previous{};
 Ref(int cc,std::vector<U> tt,std::vector<int> mm,const std::vector<std::pair<int,int>>& extra,std::array<int,3> limits):c(cc),f(tt.size()),q(K-c),caps(limits),cm((1u<<c)-1),tree(std::move(tt)),mark(std::move(mm)),tt(tables(cc)){
   unconditioned=extra.empty();
   assert(3<=c&&c<=K);assert(f>=3&&f<=K);
   for(int i=0;i<c;i++) edge(i,(i+1)%c);
   for(auto [i,j]:extra){assert(0<=i&&i<j&&j<K);assert(!(host[i]>>j&1));edge(i,j);}
   iso=0;for(int i=c;i<K;i++)if(!host[i])iso|=1u<<i;

 }
 void edge(int a,int b){host[a]|=1u<<b;host[b]|=1u<<a;}
 void upward(Bits &b){for(int j=0;j<K;j++)b|=(b&tt.lower[j])<<(1u<<j);}
 void add(U a,U b){
   if(pc(a)>maxdegree||pc(b)>maxdegree||single.test(a)||single.test(b))return;
   auto put=[&](U x,U y){auto &ptr=pairrows[x];if(!ptr)ptr=std::make_unique<Bits>();ptr->set(y);};
   put(a,b);put(b,a);
 }
 // choose reserved leaf images as sets, with a second independent reservation
 // from the unused high vertices that excludes every first reservation vertex.
 template<class Fun> void choose(U pool,int n,U chosen,const Fun& done){
   if(n==0){done(chosen);return;}
   while(pc(pool)>=n){U bit=pool&-pool;pool^=bit;choose(pool,n-1,chosen|bit,done);}
 }
 void finish(U used){
   U a=0,b=0;
   for(int u:order){
     if(tree[v0]>>u&1)a|=1u<<mp[u];
     if(v1>=0&&(tree[v1]>>u&1))b|=1u<<mp[u];
   }
   W key=W(used)|(W(a)<<K)|(W(b)<<(2*K));
   if(!embeddings.insert(key).second)return;
   if(v1<0){
     choose(ALL^used,mark[v0],0,[&](U x){single.set(a|x);});return;
   }
   if(single.test(a)||single.test(b))return;
   choose(ALL^used,mark[v0],0,[&](U x){
     if(!single.test(a|x))
       choose(ALL^(used|x),mark[v1],0,[&](U y){add(a|x,b|y);});
   });
 }
 // Fixed order, checking all edges to previously assigned vertices. No
 // component-shape approximation, no historical witness or cached output.
 void map_core(unsigned at,U used){
   if(at==order.size()){finish(used);return;}
   int u=order[at];U candidates=ALL^used;
   for(U e=previous[u];e;e&=e-1)candidates&=host[mp[id(e)]];
   while(candidates){U bit=candidates&-candidates;candidates^=bit;mp[u]=id(bit);map_core(at+1,used|bit);}
 }
 void make_rules(int a,int b){
   v0=a;v1=b;embeddings.clear();order.clear();
   U omit=1u<<a;if(b>=0)omit|=1u<<b;
   U done=omit;while(pc(done)<f){
     int chosen=-1,best=-1;
     for(int u=0;u<f;u++)if(!(done>>u&1)){
       int s=K*pc(tree[u]&done&~omit)+pc(tree[u]&~omit);
       if(s>best){chosen=u;best=s;}
     }
     assert(chosen>=0);done|=1u<<chosen;order.push_back(chosen);
   }
   U assigned=0;for(int u:order){previous[u]=tree[u]&assigned;assigned|=1u<<u;}
   map_core(0,0);
 }
 std::vector<int> capacity(const Bits &bad,int degree,int n){
   // For every actual allowed neighborhood its profile is no larger
   // than the maximum second coordinate within its first-coordinate fiber.
   Bits allowed=~bad;
   std::vector<int> maxY(c+1,-1);
   for(int a=0;a<=c;a++)for(int b=std::min(q,degree-a);b>=0;b--)
     if((allowed&*tt.classes[a][b]).any()){maxY[a]=b;break;}
   std::vector<int> dp(n*c+1,-1);dp[0]=0;
   for(int j=0;j<n;j++){
     std::vector<int> next(n*c+1,-1);
     for(int x=0;x<=j*c;x++)if(dp[x]>=0)for(int a=0;a<=c;a++)if(maxY[a]>=0)
       next[x+a]=std::max(next[x+a],dp[x]+maxY[a]);
     dp.swap(next);
   }
   return dp;
 }
 bool survives(const Goal& g,const std::vector<int>& cap,int a=0,int b=0){
   int x=g.x-a,y=g.y-b;return x>=0&&x<int(cap.size())&&y>=0&&cap[x]>=y;
 }
 std::vector<Goal> geometry(int m){
   // Only dependency on the supplied geometry upper bound, shared by the
   // original engines. All count arithmetic and profile DP independent.
   int xf=0,yf=0,zf=0;
   for(int i=0;i<K;i++)for(int j=i+1;j<K;j++)if(host[i]>>j&1){
     if(j<c)xf++;else if(i<c)yf++;else zf++;
   }
   std::vector<Goal> ans;
   for(int x=xf;x<=std::min({m,c*(c-1)/2,caps[0]});x++){
     if(c>=f&&2*x>c*(f-2))continue;
     for(int y=yf;y<=std::min(q*(c/2),caps[1]);y++){
       int z=m-x-y;
       if(z<zf||z>std::min(q*(q-1)/2,caps[2])||x>GEOM[c][y][z])continue;
       int X=K*c-2*x-y,Y=K*q-2*z-y;
       if(X>=0&&Y>=0)ans.push_back({X,Y});
     }
   }return ans;
 }
 std::vector<bool> run(int mode,const std::vector<int>& ms){
   std::vector<Claim> claims;int lambda=*std::max_element(mark.begin(),mark.end());maxdegree=K;
   for(int a=0;a<f;a++)make_rules(a,-1);
   upward(single);
   maxdegree=0;
   for(int m:ms){
     int u=std::min(K-1,std::max(f-1+lambda,((K+1)*(f-2)+1)/2-m)-1);
     Claim t{m,u,K*K-2*m,{}};auto cap=capacity(single,u,K);
     for(auto g:geometry(m))if(survives(g,cap))t.goals.push_back(g);
     t.excluded=t.goals.empty();if(!t.excluded)maxdegree=std::max(maxdegree,u);
     claims.push_back(std::move(t));
   }
   if(mode==2&&maxdegree>0){
     for(int a=0;a<f;a++)for(int b=a+1;b<f;b++)if(!(tree[a]>>b&1)&&pc(tree[a])+mark[a]<=maxdegree&&pc(tree[b])+mark[b]<=maxdegree)make_rules(a,b);
     for(auto &p:pairrows)upward(*p.second);
     std::cerr<<"pair rule rows "<<pairrows.size()<<std::endl;
     // An isolated exterior vertex can be permuted with any other such
     // isolated vertex while preserving the prescribed graph. Take the
     // first b isolated vertices; do not quotient any other symmetry.
     for(U N=0;N<SIZE;N++){
       int d=pc(N);if(d>maxdegree||single.test(N))continue;
       U chosen=N&iso,rest=iso,prefix=0;for(int i=0;i<pc(chosen);i++){U bit=rest&-rest;rest^=bit;prefix|=bit;}
       if(chosen!=prefix)continue;
       if(unconditioned){
         U a=N&cm,r=0;
         for(int j=0;j<c;j++)if(a>>j&1)r|=1u<<(c-1-j);
         bool canonical=true;
         for(int j=0;j<c&&canonical;j++)
           if((((a<<j)|(a>>(c-j)))&cm)<a||(((r<<j)|(r>>(c-j)))&cm)<a)canonical=false;
         if(!canonical)continue;
       }
       bool needed=false;for(auto &t:claims)if(!t.goals.empty()&&!t.two_survives&&d<=t.u&&K*d>=t.e)needed=true;
       if(!needed)continue;
       Bits bad=single;
       // Direct subset test of the first mask. Second masks already upward closed.
       for(U s=N;;s=(s-1)&N){auto it=pairrows.find(s);if(it!=pairrows.end())bad|=*it->second;if(!s)break;}
       auto cap=capacity(bad,d,K-1);int a=pc(N&cm),b=d-a;
       for(auto &t:claims)if(!t.goals.empty()&&!t.two_survives&&d<=t.u&&K*d>=t.e)
         for(auto g:t.goals)if(survives(g,cap,a,b)){t.two_survives=true;break;}
     }
     // Only exclude when every allowed maximum-degree neighborhood fails.
     for(auto &t:claims)if(!t.goals.empty())t.excluded=!t.two_survives;
   }
   std::vector<bool> out;for(auto &t:claims)out.push_back(t.excluded);return out;
 }
};
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 int seq,c,f,mode,ne,nm;
 while(std::cin>>seq>>c>>f>>mode>>ne>>nm){
   assert(seq>=0&&3<=f&&f<=K&&(mode==1||mode==2)&&0<=ne&&ne<=K*(K-1)/2&&0<nm&&nm<=K*(K-1)/2);
   std::array<int,3> caps;for(auto &x:caps){std::cin>>x;assert(0<=x&&x<=999);}
   std::vector<U> t(f);std::vector<int> l(f),ms(nm);for(auto &x:t)std::cin>>x;for(auto &x:l)std::cin>>x;
   std::vector<std::pair<int,int>> extra(ne);for(auto &[a,b]:extra)std::cin>>a>>b;for(auto &m:ms)std::cin>>m;
   assert(std::cin&&f+std::accumulate(l.begin(),l.end(),0)==K);
   auto ref=std::make_unique<Ref>(c,t,l,extra,caps);auto out=ref->run(mode,ms);
   std::cout<<seq<<" "<<nm;for(bool b:out)std::cout<<" "<<int(b);std::cout<<std::endl;
 }
 assert(std::cin.eof());return 0;
}
