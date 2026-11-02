#include "identity_frames.hpp"
#include <cstring>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using identity::Byte;
    using Kernel = bool (*)(const Byte *,std::size_t,Byte *,std::size_t,std::uint64_t *);
    auto kernel = reinterpret_cast<Kernel>(symbol);
    auto rows = identity::read_frames<140>("text.frames");
    auto scan = [&](std::uint64_t) {
        std::uint64_t total = 0;
        for (const auto &row : rows) {
            std::array<Byte,139> output;
            std::uint64_t written = 0;
            require(kernel(row.input.data(),row.input.size(),output.data(),output.size(),&written),
                    "stored CID formatter refused its binary frame");
            require(written == row.expected[0] && std::memcmp(output.data(),row.expected.data()+1,written) == 0,
                    "stored CID text differs from the original constructor");
            total += written;
        }
        return total;
    };
    scan(0);
    return measure(settings,scan);
}
