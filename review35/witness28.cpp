// Reads a core tree and a batch of 14-vertex hosts. Verify actual witnesses.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <bit>
#include <set>
using namespace std;
int F[14],G[14],imageOf[14],path[14],n,c;
bool edge(int u,int v){return G[u]&(1<<v);}
bool longer(int length,int unused){
    int u=path[length-1];
    if(length>c && edge(u,path[0])){
        set<int> seen;
        for(int i=0;i<length;i++){
            assert(seen.insert(path[i]).second);
            assert(edge(path[i],path[(i+1)%length]));
        }
        return true;
    }
    for(int opts=G[u]&unused;opts;opts&=opts-1){
        path[length]=__builtin_ctz(opts);
        if(longer(length+1,unused^(1<<path[length])))return true;
    }
    return false;
}
int allowed[14];
bool embed(int todo,int avail){
    if(!todo){
        set<int> seen;
        for(int i=0;i<n;i++){
            assert(seen.insert(imageOf[i]).second);
            for(int j=0;j<i;j++)if(F[i]&(1<<j))assert(edge(imageOf[i],imageOf[j]));
        }
        return true;
    }
    int best=-1,choices=0,minimum=15;
    for(int rest=todo;rest;rest&=rest-1){
        int v=__builtin_ctz(rest),cand=allowed[v]&avail;
        for(int mapped=F[v]&~todo;mapped;mapped&=mapped-1)
            cand&=G[imageOf[__builtin_ctz(mapped)]];
        if(!cand)return false;
        if(__builtin_popcount(cand)<minimum){
            best=v;choices=cand;minimum=__builtin_popcount(cand);
        }
    }
    for(;choices;choices&=choices-1){
        imageOf[best]=__builtin_ctz(choices);
        if(embed(todo^(1<<best),avail^(1<<imageOf[best])))return true;
    }
    return false;
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int total=0,rows;
    while(cin>>n>>c>>rows){
        assert(n>0&&n<=14&&c>=3&&c<=14);
        for(int i=0;i<n;i++)cin>>F[i];
        while(rows-->0){
            for(int &a:G){cin>>a;assert(cin&&a>=0&&a<(1<<14));}
            for(int i=0;i<n;i++){
                allowed[i]=0;
                for(int j=0;j<14;j++)
                    if(__builtin_popcount(G[j])>=__builtin_popcount(F[i]))allowed[i]|=1<<j;
            }
            bool ok=embed((1<<n)-1,16383);
            // A cycle longer than c must use a vertex outside the base cycle.
            for(int j=13;j>=c&&!ok;j--){path[0]=j;ok=longer(1,(1<<j)-1);}
            assert(ok);++total;
        }
    }
    cout<<total<<endl;
}
