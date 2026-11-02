#include "bench.hpp"
#include <array>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Word = std::uint64_t;
    using Rotate = bool (*)(Word,Word,Word,Word,Word *,Word *,Word *,Word *,Word *);
    auto rotate = reinterpret_cast<Rotate>(symbol);
    Word far = settings.shape == "wide", interior = settings.shape == "interior";
    std::array<Word,64> input{};
    Word state = settings.seed;
    for (auto &value : input) { state = state*6364136223846793005ULL + 1442695040888963407ULL; value = state; }
    std::array<Word,5> out{};
    auto call = [&](Word i) { return rotate(input[i&63],i,far,interior,&out[0],&out[1],&out[2],&out[3],&out[4]); };
    for (Word i = 0; i < input.size(); ++i) {
        Word value = far ? input[i] : input[i]&UINT32_MAX, shift = far ? 33+(i%16) : i%32;
        Word left = interior ? value : value<<(shift%64), complement = 32-shift, right = value>>(complement%64);
        std::array<Word,5> expected{left,complement,right,left|right,(left|right)&UINT32_MAX};
        require(call(i) && expected == out, "all live rotate words");
    }
    return measure(settings,[&](Word i) { call(i); return out[0]+out[2]+out[4]; });
}
