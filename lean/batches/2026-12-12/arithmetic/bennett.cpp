/*
  Finite modular sieve for OEIS A308394.R2.H2.R1, hypotheses H1 and H2.
  Build: g++ -O3 -std=c++17 -Wall -Wextra -pedantic bennett.cpp -o bennett
  Run:   ./bennett 100000000000      (inclusive bound, default 10^11)

  Both statements require p prime, p>=73, p=1 mod 24, and with k=(r+1)/2
  a positive integer, b=3 (H1) or 5 (H2), they imply
                    b does not divide k,  p^(2k)-p = q^b-q.
  For b=5 it is necessary that p=1 mod 240. Indeed, q>p is an odd prime,
  so 16 divides q^4-1, and 5 divides q^5-q by Fermat's theorem. Thus
  80 divides p*(p^r-1) and hence p^r-1, since p is prime >5. Every unit
  modulo 80 has fourth power 1, so odd r forces p=1 mod 80. Combine
  with p=1 mod 24 to obtain p=1 mod 240.

  For each modulus M for k, impose all tests from odd primes L satisfying
  (L-1)/2 | M. For p != L, p^(2k) modulo L depends only on k mod (L-1)/2.
  For p = L it is zero even when k is represented by 0, since k>0.
  In either case p^(2k)-p modulo L must be in the entire image of x^b-x.
  The tests allow unrelated x for different primes. They are necessary
  conditions only. Counts of classes refer to pairs (p, k mod M).
  No upper bound on k or q is used. This is not a Lean certificate.
*/
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using U = std::uint32_t;
using W = std::uint64_t;
using Byte = unsigned char;
constexpr std::array<U, 7> periods{60, 360, 2520, 27720, 55440, 720720, 4324320};

bool prime(U n) {
    if (n < 2) return false;
    for (U d = 2; W(d)*d <= n; ++d)
        if (n % d == 0) return false;
    return true;
}

// Partition the progression p = 24*i + 1 into segments of 2^20 indices.
// In the stride 240 case, generate all primes by the same stride 24 sieve
// and select every tenth index. For any prime t > 3 we have t^2 = 1 mod 24.
// Start marking at t^2. Smaller composite multiples have a smaller prime factor.
// Further multiples recur every t indices.
std::vector<U> factors(W bound) {
    std::vector<U> small;
    for (U t=5; W(t)*t<=bound; t+=2) if (prime(t)) small.push_back(t);
    return small;
}

template<class Func>
void scan_primes(const std::vector<U>& small, W bound, U stride, Func visit) {
    const W width = 1ULL<<20;
    const W stop = (bound-1)/24+1;
    std::vector<bool> bad(width);
    for (W lo=0; lo<stop; lo+=width) {
        const W hi = std::min(stop,lo+width);
        std::fill(bad.begin(),bad.end(),false);
        for (U t:small) {
            W i=(W(t)*t-1)/24;
            if (i>=hi) break;
            if (i<lo) i+=((lo-i+t-1)/t)*t;
            for (;i<hi;i+=t) bad[i-lo]=true;
        }
        W start=std::max<W>(lo,3);
        for (W i=((start+stride-1)/stride)*stride; i<hi; i+=stride) {
            if (!bad[i-lo]) visit(24*i+1);
        }
    }
}

U modpow(U x, U e, U L) {
    U z=1;
    for (; e; e>>=1) {
        if (e & 1) z=W(z)*x % L;
        x=W(x)*x % L;
    }
    return z;
}

struct Test {
    U L, d;                          // prime and exponent period
    std::vector<Byte> image;
    std::vector<W> masks;            // [p mod L][block of 60 values of k]
    std::vector<Byte> answers;       // [p mod L][k mod d] for small later tests

    Test(U ell, U b, U M) : L(ell), d((L-1)/2), image(L,0) {
        for (U x=0; x<L; ++x) image[(modpow(x,b,L)+L-x)%L]=1;
        if (M<=2520) masks.assign(L*(M/60),0);
        else if (L<=2100) answers.assign(L*d,0);
        else return;
        const U width = masks.empty() ? d : M;
        for (U a=0; a<L; ++a) {
            U y = (a==0 ? 0 : 1);    // positive k in the zero residue class
            U step = W(a)*a % L;
            for (U k=0; k<width; ++k) {
                if (image[(y+L-a)%L]) {
                    if (masks.empty()) answers[a*d+k]=1;
                    else masks[a*(M/60)+k/60] |= W(1) << (k%60);
                }
                y=W(y)*step % L;
            }
        }
    }
    bool accepts(U a, U k) const {
        if (!answers.empty()) return answers[a*d+k%d];
        if (a==0) return true;       // zero is in the image
        return image[(modpow(a,2*(k%d),L)+L-a)%L];
    }
};

struct Stage {
    U M;
    std::vector<Test> tests;
    W primes_left=0, classes_left=0;
    Stage(U b, U m, U prev) : M(m) {
        if (prev && M%prev) throw std::logic_error("incompatible periods");
        for (U d=1; d<=M; ++d)
            if (M%d==0 && (!prev || prev%d) && prime(2*d+1))
                tests.emplace_back(2*d+1,b,M);
    }
};

// The first three stages work on 60-bit words. Block j at a new stage
// descends from j mod (previous number of blocks) at the preceding stage.
template<U N, U Prev>
bool masked(Stage &s, W p, const W *src, W *dst) {
    for (U j=0; j<N; ++j) dst[j]=src[j%Prev];
    for (auto &t : s.tests) {
        const W *row=t.masks.data()+(p%t.L)*N;
        for (U j=0; j<N; ++j) dst[j]&=row[j];
    }
    U survivors=0;
    for (U j=0; j<N; ++j) survivors+=__builtin_popcountll(dst[j]);
    if (!survivors) return false;
    ++s.primes_left;
    s.classes_left+=survivors;
    return true;
}

bool check(const std::vector<U> &small, W bound, U b) {
    const U stride=(b==3 ? 1 : 10);
    std::vector<Stage> stages;
    U prev=0;
    for (U m : periods) {
        stages.emplace_back(b,m,prev);
        prev=m;
    }
    W initial=0, candidates=0;
    for (U k=0; k<60; ++k) if (k%b) initial|=W(1)<<k;
    std::vector<U> ks;
    ks.reserve(27720);
    std::cout << "b=" << b << "  73 <= p <= " << bound
              << "  p = 1 mod " << 24*stride << std::endl;
    scan_primes(small,bound,stride,[&](W p) {
        ++candidates;
        W first[1], second[6], third[42];
        if (!masked<1,1>(stages[0],p,&initial,first)) return;
        if (!masked<6,1>(stages[1],p,first,second)) return;
        if (!masked<42,6>(stages[2],p,second,third)) return;
        ks.clear();
        for (U j=0; j<42; ++j)
            for (W bits=third[j]; bits; bits&=bits-1)
                ks.push_back(60*j+__builtin_ctzll(bits));

        // Later stages use explicit lists. Lift every surviving class once
        // for each possible offset and then compact the list after each test.
        for (U j=3; j<stages.size() && !ks.empty(); ++j) {
            auto &s=stages[j];
            U old=stages[j-1].M;
            const auto count=ks.size();
            for (U offset=old; offset<s.M; offset+=old)
                for (std::size_t u=0; u<count; ++u) ks.push_back(ks[u]+offset);
            for (auto &t : s.tests) {
                U a=p%t.L, out=0;
                for (U k : ks) if (t.accepts(a,k)) ks[out++]=k;
                ks.resize(out);
                if (ks.empty()) break;
            }
            if (!ks.empty()) ++s.primes_left;
            s.classes_left+=ks.size();
        }
        for (U k : ks)
            std::cout << "survivor p=" << p << " k=" << k << " mod " << periods.back() << '\n';
    });
    std::cout << "candidate primes " << candidates
              << "\nperiod new_tests cumulative_tests primes_left classes_left\n";
    U cumulative=0;
    for (const auto &s : stages) {
        cumulative+=s.tests.size();
        std::cout << s.M << ' ' << s.tests.size() << ' ' << cumulative << ' '
                  << s.primes_left << ' ' << s.classes_left << '\n';
    }
    bool empty=stages.back().primes_left==0;
    std::cout << (empty ? "No survivors." : "Some classes remain.") << std::endl;
    return empty;
}

int main(int argc, char **argv) {
    W limit=100000000000;
    if (argc==2) {
        std::size_t n=0;
        limit=std::stoull(argv[1],&n);
        if (argv[1][n]) throw std::invalid_argument("invalid bound");
    }
    if (argc>2 || limit<73 || limit>100000000000)
        throw std::invalid_argument("usage: ./bennett [inclusive_bound_in_73_to_100000000000]");
    auto small=factors(limit);
    bool h1=check(small,limit,3);
    bool h2=check(small,limit,5);
    return h1 && h2 ? 0 : 1;
}
