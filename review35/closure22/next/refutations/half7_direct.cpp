// Independent direct center-and-arms test for the six-vertex half tree.
// Test every 12-edge graph (monotonicity handles all larger sizes).
#include <cassert>
#include <cstdio>
#include <cstdint>
using U=uint32_t;
int main(){
 int edges[21][2],j=0;
 for(int a=0;a<7;a++)for(int b=a+1;b<7;b++){edges[j][0]=a;edges[j++][1]=b;}
 assert(j==21);long counts[22]={},miss[22]={};
 for(U mask=0;mask<(1u<<21);mask++){
   int m=__builtin_popcount(mask);if(m!=11&&m!=12)continue;
   U G[7]={};for(int e=0;e<21;e++)if(mask>>e&1){int a=edges[e][0],b=edges[e][1];G[a]|=1u<<b;G[b]|=1u<<a;}
   bool found=false;
   for(int r=0;r<7&&!found;r++)for(int a=0;a<7&&!found;a++)if(G[r]>>a&1)
    for(int b=a+1;b<7&&!found;b++)if(G[r]>>b&1)
     for(int d=0;d<7&&!found;d++)if(d!=a&&d!=b&&(G[r]>>d&1)){
       U free=127u^((1u<<r)|(1u<<a)|(1u<<b)|(1u<<d));
       U A=G[a]&free,B=G[b]&free;
       for(U x=A;x;x&=x-1){U u=x&-x;if(B&~u){found=true;break;}}
     }
   counts[m]++;miss[m]+=!found;
 }
 assert(counts[11]==352716&&counts[12]==293930&&miss[11]==42&&miss[12]==0);
 std::printf("DIRECT HALF-TREE TEST: 11 edges %ld hosts, %ld free; 12 edges %ld hosts, %ld free; ex(7,B)=11\n",counts[11],miss[11],counts[12],miss[12]);
}
