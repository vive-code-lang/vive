#include "bench.hpp"
#include <vector>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Byte = std::uint8_t; using Word = std::uint64_t;
    using Extract = bool (*)(const Byte *, std::size_t, Byte *, std::size_t, Word, Word, Word, Word);
    auto extract = reinterpret_cast<Extract>(symbol);
    constexpr unsigned count = 352;
    const unsigned unit = settings.shape == "rgb48" ? 2 : 1;
    const unsigned channels = settings.shape == "rgba" ? 4 : settings.shape == "ya8" ? 2 : 3;
    const unsigned step = unit*channels;
    std::vector<Byte> input(count*step+1), output(count*unit+2, 0xa5);
    for (std::size_t i = 0; i < input.size(); ++i) input[i] = (i*43+settings.seed) ^ (i>>5);
    auto call = [&](unsigned component) {
        return extract(input.data()+1, count*step, output.data()+1, count*unit, count, step, unit, component);
    };
    for (unsigned channel = 0; channel < channels; ++channel) {
        require(call(channel), "packed plane row refused");
        for (unsigned i = 0; i < count; ++i)
            for (unsigned b = 0; b < unit; ++b)
                require(output[1+i*unit+b] == input[1+i*step+channel*unit+b], "packed plane sample");
        require(output.front() == 0xa5 && output.back() == 0xa5, "packed plane row boundary");
    }
    return measure(settings, [&](Word i) {
        call(settings.shape == "rgba" ? 3 : i%channels);
        return output[1+(i%count)*unit];
    });
}
