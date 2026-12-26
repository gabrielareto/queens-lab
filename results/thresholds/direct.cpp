// List every optimum by inspecting all q-subsets of the n^2 cell indices.
// C++17, with the population-count intrinsic of GCC or Clang. No pruning.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = std::array<std::uint64_t,4>;
using Tuple = std::array<int,4>;

int main() {
    for (int n=2; n<=16; ++n) {
        const int N=n*n;
        Mask lines[4][33]{};
        Mask cover[256]{};
        int label[256][4]{};
        for (int z=0; z<N; ++z) {
            const int x=z/n, y=z%n;
            label[z][0]=x;
            label[z][1]=y;
            label[z][2]=x+y;
            label[z][3]=x-y+n;
            for (int a=0; a<4; ++a)
                lines[a][label[z][a]][z/64] |= std::uint64_t(1)<<(z%64);
        }
        for (int z=0; z<N; ++z)
            for (int a=0; a<4; ++a)
                for (int w=0; w<4; ++w)
                    cover[z][w] |= lines[a][label[z][a]][w];
        for (int q=2; q<=4; ++q) {
            int best=0;
            std::vector<Tuple> family;
            // Repeat the last index to pad short tuples. Bitwise OR is idempotent.
            for (int a=0; a<N; ++a)
            for (int b=a+1; b<N; ++b)
            for (int c=(q>=3?b+1:b); c<(q>=3?N:b+1); ++c)
            for (int d=(q==4?c+1:c); d<(q==4?N:c+1); ++d) {
                int score=0;
                for (int w=0; w<4; ++w)
                    score += __builtin_popcountll(cover[a][w] | cover[b][w] |
                                                 cover[c][w] | cover[d][w]);
                if (score>best) {
                    best=score;
                    family.clear();
                }
                if (score==best) family.push_back({a,b,c,d});
            }
            for (const Tuple& I : family) {
                std::cout << q << ' ' << n << ' ' << best;
                for (int j=0; j<q; ++j) std::cout << ' ' << I[j];
                std::cout << '\n';
            }
        }
    }
}
