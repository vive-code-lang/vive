// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <vector>

namespace {
using Word = std::uint64_t;
using Image = std::array<Word,3>;
using Compose = bool (*)(Word, Word, Word, Word, Word, Word *);
struct Composition { Word slot, first; Image next; };
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    require(settings.shape == "head-operands", "unknown head-set shape");
    const auto compose = reinterpret_cast<Compose>(symbol);
    // Identity, add, supersede and supersede-ahead on absent, ahead and live states.
    constexpr std::array<Image,4> funcs{{{0,0,0}, {3,1,0}, {0,0,1}, {2,0,1}}};
    std::vector<Composition> inputs;
    for (const auto &first : funcs) for (const auto &second : funcs) {
        for (unsigned state = 0; state < 3; ++state) {
            const Word image = first[state];
            const Word expected = image == 0 ? state + 1 : second[image - 1] == 0 ? 0 : image;
            Word source = UINT64_MAX;
            require(compose(state+1,image,second[0],second[1],second[2],&source) && source == expected,
                    "incorrect composed head-set image");
            inputs.push_back({state + 1,image,second});
        }
    }
    Word result = 71;
    require(!compose(3,4,0,1,3,&result) && result == 71, "invalid head image was published");
    return measure(settings, [&](Word) {
        Word checksum = 0;
        for (const auto &c : inputs) {
            Word source = 0;
            const bool ok = compose(c.slot,c.first,c.next[0],c.next[1],c.next[2],&source);
            checksum += source + ok;
        }
        return checksum;
    });
}
