// Independent leaf-attachment enumeration, rooted at tree center(s).
// No historical libraries, canonicalizer, or target counts used for checks.
#include <algorithm>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <queue>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using Graph=vector<vector<int>>;
string root(const Graph&g,int v,int parent) {
    vector<string> children;
    for(int w:g[v]) if(w!=parent) children.push_back(root(g,w,v));
    sort(children.begin(),children.end());
    string result="(";
    for(auto& x:children) result+=x;
    return result+")";
}
string canon(const Graph&g) {
    int n=g.size(); if(n==1)return "()";
    vector<int> d(n);queue<int> leaves;
    for(int v=0;v<n;v++){d[v]=g[v].size();if(d[v]==1)leaves.push(v);}
    int remain=n;
    while(remain>2){
        int l=leaves.size();assert(l>=2);remain-=l;
        for(int i=0;i<l;i++){int v=leaves.front();leaves.pop();d[v]=0;
            for(int w:g[v]) if(d[w]>0 && --d[w]==1)leaves.push(w);
        }
    }
    assert((int)leaves.size()==remain);
    int u=leaves.front();leaves.pop();
    if(remain==1)return root(g,u,-1);
    int v=leaves.front();
    string a=root(g,u,v),b=root(g,v,u);
    if(b<a)swap(a,b);
    return "["+a+b+"]";
}
int main(int argc,char**argv) {
    assert(argc==2);
    ifstream in(argv[1]);assert(in);
    map<int,vector<Graph>> by;
    by[1].push_back(Graph(1));
    string line;
    while(getline(in,line)){
        istringstream ss(line);int n;assert(ss>>n);assert(n>=2&&n<=17);
        Graph g(n);vector<int> stack;
        for(int v=0;v<n;v++){
            int d;assert(ss>>d);assert(v==0?d==0:(d>=1&&d<=(int)stack.size()));
            stack.resize(d);if(v){int w=stack.back();g[w].push_back(v);g[v].push_back(w);}stack.push_back(v);
        }
        int extra;assert(!(ss>>extra));by[n].push_back(move(g));
    }
    long long attachments=0;
    for(int n=2;n<=17;n++){
        set<string> expected,actual;
        for(auto& g:by[n]) assert(actual.insert(canon(g)).second);
        for(auto& old:by[n-1]) for(int w=0;w<n-1;w++){
            Graph g=old;g.push_back({w});g[w].push_back(n-1);
            expected.insert(canon(g));attachments++;
        }
        assert(actual==expected);
        cout<<n<<" exact unlabeled trees "<<actual.size()<<"; cumulative attachments "<<attachments<<endl;
    }
    cout<<"COMPLETE inductive tree inventory; "<<attachments<<" attachments"<<endl;
}
