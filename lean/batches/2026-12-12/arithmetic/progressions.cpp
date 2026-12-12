/*
  Independent count of 73 <= prime p <= N, p = 1 (mod M), for M=24 and M=240.
  Build: g++ -O3 -Wall -Wextra -pedantic -std=c++17 progressions.cpp -o progressions
  Run:   ./progressions                 (default N = 10^11)
         ./progressions 1000000000      (optional smaller inclusive bound)

  Each progression gets its own sieve. For every ordinary prime t <= sqrt(N)
  coprime to M, mark the indices i satisfying i = -1/M (mod t) and M*i+1 > t.
  The strict inequality leaves the prime t itself unmarked. Every composite
  M*i+1 <= N has a prime divisor <= sqrt(N) coprime to M, so none survives.
  This uses no square congruence or shared sieve between the progressions.
*/
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using I = std::int64_t;

std::vector<I> small_primes(I N) {
    I root=1;
    while ((root+1)*(root+1)<=N) ++root;
    std::vector<char> composite(root+1,0);
    std::vector<I> divisors;
    for (I t=2;t<=root;++t) if (!composite[t]) {
        divisors.push_back(t);
        for (I j=2*t;j<=root;j+=t) composite[j]=1;
    }
    return divisors;
}

// Extended Euclid returns a residue v for which M*v = -1 mod t.
I negative_inverse(I M,I t) {
    I a=M,b=t,u=1,v=0;
    while (b) {
        I q=a/b;
        a-=q*b; std::swap(a,b);
        u-=q*v; std::swap(u,v);
    }
    return ((-u)%t+t)%t;
}

I count_primes(I M,I N,const std::vector<I>& divisors) {
    constexpr I width=262144;
    const I first=(72+M-1)/M, last=(N-1)/M;
    struct Skip { I step, next; };
    std::vector<Skip> marks;
    for (I t:divisors) if (M%t!=0) {
        I lower=std::max(first,(t+M-1)/M);
        I j=negative_inverse(M,t);
        j+=((lower-j+t-1)/t)*t;
        marks.push_back({t,j});
    }
    std::vector<unsigned char> alive(width);
    I total=0;
    for (I lo=first;lo<=last;lo+=width) {
        I size=std::min(width,last-lo+1);
        std::fill_n(alive.begin(),size,1);
        for (auto& m:marks) {
            I i=m.next;
            for (;i<lo+size;i+=m.step) alive[i-lo]=0;
            m.next=i;
        }
        total+=std::accumulate(alive.begin(),alive.begin()+size,0);
    }
    return total;
}

int main(int argc,char** argv) {
    if (argc>2) return 2;
    I N=argc==2 ? std::stoll(argv[1]) : 100000000000LL;
    if (N<73 || N>100000000000LL) return 2;
    auto divisors=small_primes(N);
    for (I M:{24,240}) {
        auto count=count_primes(M,N,divisors);
        std::cout<<"73 <= prime p <= "<<N<<", p = 1 mod "<<M<<": "<<count<<std::endl;
    }
}
