#include "bench.hpp"
#include <vector>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Byte = std::uint8_t; using Word = std::uint64_t;
    using Swap = bool (*)(const Byte *, std::size_t, Byte *, std::size_t, Word *);
    auto swap = reinterpret_cast<Swap>(symbol);
    const std::size_t size = settings.shape == "gray16" ? 640 : 1920;
    std::vector<Byte> input(size+1), output(size+2, 0xa5);
    for (std::size_t i = 0; i < size; ++i) input[i+1] = (i*37 + settings.seed) ^ (i>>3);
    Word samples = 0;
    auto call = [&] { return swap(input.data()+1, size, output.data()+1, size, &samples); };
    require(call() && samples == size, "Netpbm endian map byte count");
    for (std::size_t i = 0; i < size; ++i)
        require(output[i+1] == input[(i^1)+1], "Netpbm endian map sample byte");
    require(output.front() == 0xa5 && output.back() == 0xa5, "Netpbm row boundaries");
    return measure(settings, [&](Word i) { call(); return samples + output[1+i%size]; });
}
