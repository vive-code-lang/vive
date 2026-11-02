#pragma once
#include "bench.hpp"
#include <array>

namespace quotients {
using Word = std::uint64_t;
enum class Root { limited, record, dead };
inline bench::Sample exercise(void *symbol, const bench::Settings &settings, Root root) {
    using Four = bool (*)(Word,Word,Word,Word,Word *);
    using Three = bool (*)(Word,Word,Word,Word *);
    std::array<Word,256> values{}, divisors{}, factors{}, sizes{};
    Word state = settings.seed;
    for (std::size_t i = 0; i < values.size(); ++i) {
        state = state*6364136223846793005ULL+1442695040888963407ULL;
        values[i] = state; divisors[i] = 1+((state>>32)&0xffff);
        Word q = state/divisors[i];
        factors[i] = i%2 ? q : q-1;
        sizes[i] = 36*(state/36)+(settings.shape == "partial" && i%2);
    }
    const Word mode = settings.shape == "quotient" ? 0 : settings.shape == "remainder" ? 1 : 2;
    auto call = [&](unsigned index, Word &answer) {
        Word n = values[index], d = divisors[index];
        if (root == Root::dead) return reinterpret_cast<Three>(symbol)(n,d,mode,&answer);
        if (root == Root::limited)
            return reinterpret_cast<Four>(symbol)(n,d,factors[index],0,&answer);
        return reinterpret_cast<Four>(symbol)(sizes[index],0,0,0,&answer);
    };
    for (unsigned i = 0; i < values.size(); ++i) {
        Word answer = UINT64_MAX;
        bool refused = root == Root::record && settings.shape == "partial" && i%2;
        Word want = root == Root::limited ? !(i%2) : root == Root::record ? values[i]/36 :
                    mode == 0 ? values[i]/divisors[i] : mode == 1 ? values[i]%divisors[i] : 37;
        bench::require(call(i,answer) == !refused && answer == (refused ? UINT64_MAX : want),
                       "checked quotient result");
    }
    return bench::measure(settings,[&](Word i) { Word answer = UINT64_MAX; call(i&255,answer); return answer; });
}
}
