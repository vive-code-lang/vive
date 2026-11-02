#include "bench.hpp"
#include <array>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Byte = std::uint8_t; using Word = std::uint64_t;
    using Loop = bool (*)(const Byte *,std::size_t,Byte *,std::size_t,Word,Word,Word,Word *);
    auto loop = reinterpret_cast<Loop>(symbol);
    Word mode = settings.shape == "gather" ? 0 : settings.shape == "map" ? 1 : settings.shape == "project-samples" ? 2 : 3;
    Word start = settings.shape == "project-override" ? 40 : mode == 2 ? 1 : 0;
    constexpr Word stop = 192;
    // Keep mapped samples representable as bytes, exactly as in the checked writer.
    std::array<Byte,stop> input{};
    for (std::size_t i = 0; i < input.size(); ++i) input[i] = (i*13+settings.seed)%128;
    const std::size_t readable = mode == 0 ? 4 : mode == 3 ? stop/2 : input.size();
    std::array<Byte,stop+2> output; output.fill(0xa5);
    auto expected = output;
    Word sum = 0, i = (mode == 0 || mode == 2) ? start : 0;
    for (; i < stop; i += mode == 1 ? 1 : 3) {
        if (!mode) {
            auto j = (i+3)%4; expected[j] = input[j]; sum += input[j];
        } else if (mode == 1) {
            auto digit = input[i]%8;
            Word value = (digit > 3 ? 12^digit : digit+80)+i%4;
            expected[i] = value;
            if (digit == 2) expected[stop] = value;
        } else {
            Word value = input[i/2];
            if (mode == 3) value = (i/2+1 >= (start ? start : readable)) ? value^99 : value+1;
            value += i%4; expected[i] = value; sum += value;
        }
    }
    Word want = mode == 0 || mode == 2 ? sum : i, answer = 0;
    auto call = [&] { return loop(input.data(),readable,output.data(),stop+1,mode,start,stop,&answer); };
    require(call() && answer == want && output == expected, "periodic byte loop output");
    return measure(settings,[&](Word i) { call(); return answer+output[i%stop]; });
}
