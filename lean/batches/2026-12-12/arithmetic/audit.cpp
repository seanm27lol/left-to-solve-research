#include <vector>
#include <cstdint>
#include <iostream>
#include <algorithm>
using namespace std;
using I=long long;
constexpr int B=1000000000;
vector<bool> odd_composite(B/2+1);
int a[]={60,360,2520,27720,55440,720720};
int primes[2][7]={},classes[2][7]={};
I power(I x,I n,I d) {
    I result=1;
    while(n>0) {
        if(n%2) result=result*x%d;
        x=x*x%d;
        n/=2;
    }
    return result;
}
struct Test {
    int m;
    vector<unsigned char> image;
    vector<vector<unsigned char>> lookup;
    Test(int mod,int b) : m(mod), image(m,0) {
        for(I x=0; x<m; ++x) {
            I u=x*x%m;
            if(b==5) u=u*u%m;
            image[(u*x+m-x)%m]=1;
        }
        // Store *all* exponents (odd and even) modulo m-1, with 0 mapped to m-1.
        if(m<1200) {
            lookup.resize(m-1,vector<unsigned char>(m));
            for(int r=0;r<=m-2;r++)
                for(int x=0;x<m;x++)
                   lookup[r][x]=image[(power(x,r?r:m-1,m)+m-x)%m];
        }
    }
    bool pass(int p,int e) const {
        if(m<1200) return lookup[e%(m-1)][p%m];
        return image[(power(p%m,e,m)+m-p%m)%m];
    }
};
vector<Test> tests[2][6];
bool go(const int branch,int p,int e,int h) {
    auto &qs=tests[branch][h];
    for(const auto &q:qs) if(!q.pass(p,e)) return false;
    ++classes[branch][h+1];
    if(h==5) cerr<<"Unexpected survivor "<<p<<" "<<e<<endl;
    return true;
}
int main() {
    for(int m=3;m*m<=B;m+=2) if(!odd_composite[m/2])
        for(I n=I(m)*m;n<=B;n+=2*m) odd_composite[n/2]=true;
    for(int m=3;m<=2*a[5]+1;m+=2) if(!odd_composite[m/2]) {
        for(int h=0;h<6;h++) if((2*a[h])%(m-1)==0) {
            for(int u=0;u<2;u++) tests[u][h].emplace_back(m,3+u*2);
            break;
        }
    }
    vector<int> cur,nxt;
    for(int p=73;p<=B;p+=24) if(!odd_composite[p/2]) {
      for(int u=0;u<2;u++){
        if(u==1 && (p%16!=1 || p%5!=1)) continue;
        ++primes[u][0];
        cur.clear();
        for(int e=2;e<=120;e+=2)
            if(e%(3+u*2) && go(u,p,e,0)) cur.push_back(e);
        if(!cur.empty()) ++primes[u][1];
        for(int h=1;h<6 && !cur.empty();h++) {
            nxt.clear();
            for(int e:cur) {
                for(int f=e;f<=2*a[h];f+=2*a[h-1])
                    if(go(u,p,f,h)) nxt.push_back(f);
            }
            if(!nxt.empty()) ++primes[u][h+1];
            cur.swap(nxt);
        }
      }
      if(p%10000000<24) cerr<<"p="<<p<<endl;
    }
    for(int u=0;u<2;u++){
        cout<<"b="<<(3+2*u)<<endl;
        for(int h=0;h<7;h++)
          cout<<(h==0?0:a[h-1])<<" "<<primes[u][h]<<" "<<classes[u][h]<<endl;
    }
}
