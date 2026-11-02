#include "bench.hpp"
#include <array>
#include <fstream>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Word = std::uint64_t;
    using Kernel = bool (*)(Word, Word, Word, Word *);
    const auto kernel = reinterpret_cast<Kernel>(symbol);
    constexpr std::array<std::string_view,3> modes{"strict", "lossy", "encode"};
    constexpr std::array<std::string_view,4> shapes{"ascii", "bmp", "surrogates", "unpaired-tail"};
    const auto split = settings.shape.find('-');
    const auto mode = std::find(modes.begin(), modes.end(), settings.shape.substr(0,split)) - modes.begin();
    const auto shape = std::find(shapes.begin(), shapes.end(), settings.shape.substr(split+1)) - shapes.begin();
    std::ifstream oracle("oracle.tsv");
    Word n, row_shape, row_mode, digest, result = 0, checked = 0;
    while (oracle >> n >> row_shape >> row_mode >> digest) {
        if (row_shape != Word(shape) || row_mode != Word(mode)) continue;
        result = ~digest;
        require(kernel(n, shape, mode, &result) && result == digest, "incorrect UTF-16 conversion digest");
        ++checked;
    }
    require(checked == 6, "missing UTF-16 oracle rows");
    return measure(settings, [&](Word) { const auto ok = kernel(4096, shape, mode, &result); return result + ok; });
}
