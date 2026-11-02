#include "bench.hpp"
#include <array>
#include <vector>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Byte = std::uint8_t; using Word = std::uint64_t;
    using Mutate = bool (*)(const Byte *, std::size_t, Byte *, std::size_t, Word, Word,
                            Word, Word, Word, Word, Word *);
    auto mutate = reinterpret_cast<Mutate>(symbol);
    auto shape = settings.shape;
    std::array<Byte,256> input{};
    for (std::size_t i = 0; i < input.size(); ++i) input[i] = 'A'+(i+settings.seed)%23;
    Word first = 0, stop = input.size(), prefix = 0, capacity = input.size(), op = 0, arg = 0;
    if (shape == "append-shifted-reserved" || shape == "append-shifted-grow") {
        first = 1; stop -= 1; prefix = 3;
        capacity = shape == "append-shifted-grow" ? prefix : prefix+input.size();
    } else if (shape == "push-ascii" || shape == "push-four-byte-grow") {
        op = 1; prefix = 7; first = stop = 0;
        capacity = shape == "push-ascii" ? 16 : 7;
        arg = shape == "push-ascii" ? 65 : 0x10ffff;
    } else if (shape == "reserve-fits" || shape == "reserve-grows") {
        op = 2; prefix = 8; first = stop = 0; arg = 120;
        capacity = shape == "reserve-fits" ? 256 : 8;
    }
    std::vector<Byte> expected(prefix,'A'), output(input.size()+16,0xa5);
    if (!op) expected.insert(expected.end(),input.begin()+first,input.begin()+stop);
    else if (op == 1 && arg == 65) expected.push_back('A');
    else if (op == 1) expected.insert(expected.end(),{0xf4,0x8f,0xbf,0xbf});
    Word needed = op == 2 ? prefix+arg : expected.size();
    Word final_capacity = needed > capacity ? std::max({needed,capacity*2,Word{8}}) : capacity;
    Word digest = 33*expected.size()+final_capacity, answer = 0;
    expected.resize(output.size(),0xa5);
    auto call = [&] { return mutate(input.data(),input.size(),output.data(),output.size(),capacity,prefix,
                                    first,stop,op,arg,&answer); };
    require(call() && answer == digest && output == expected, "UTF-8 mutation bytes and capacity");
    return measure(settings, [&](Word i) { call(); return answer+output[i%8]; });
}
