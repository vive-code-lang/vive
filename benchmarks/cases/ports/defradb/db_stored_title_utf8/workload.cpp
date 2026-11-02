#include "bench.hpp"
#include <cstdio>
#include <vector>

using Bytes = std::vector<std::uint8_t>;

static std::vector<Bytes> stored_titles() {
    FILE *input = popen("gzip -dc titles.frames.gz", "r");
    bench::require(input != nullptr, "cannot open stored title fixture");
    std::uint32_t count;
    bench::require(std::fread(&count, sizeof count, 1, input) == 1 && count == 19,
                   "stored title count differs");
    std::vector<Bytes> titles;
    std::size_t total = 0;
    for (std::uint32_t row = 0; row < count; ++row) {
        std::uint32_t size;
        bench::require(std::fread(&size, sizeof size, 1, input) == 1 && std::fgetc(input) == 1,
                       "invalid original title header");
        titles.emplace_back(size);
        bench::require(std::fread(titles.back().data(), 1, size, input) == size, "truncated stored title");
        total += size;
    }
    bench::require(std::fgetc(input) == EOF && pclose(input) == 0 && total == 1262869,
                   "stored title input differs");
    return titles;
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Kernel = bool (*)(const std::uint8_t *, std::size_t);
    auto validate = reinterpret_cast<Kernel>(symbol);
    auto titles = stored_titles();
    for (const Bytes &invalid : std::vector<Bytes>{{0xe0,0x9f,0x80}, {0xed,0xa0,0x80},
                                                   {0xf4,0x90,0x80,0x80}, {0xe2,0x82}}) {
        require(!validate(invalid.data(), invalid.size()), "accepted malformed UTF-8");
    }
    auto scan = [&](std::uint64_t) {
        std::uint64_t valid = 0;
        for (const auto &title : titles) valid += validate(title.data(), title.size());
        return valid;
    };
    require(scan(0) == titles.size(), "rejected an original stored title");
    return measure(settings, scan);
}
