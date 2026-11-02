#include "bench.hpp"
#include <string>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Word = std::uint64_t;
    auto call = reinterpret_cast<bool (*)(Word, Word *)>(symbol);
    const Word depth = std::stoull(std::string(settings.shape));
    const Word expected = 5 + 10 * (depth / 2) + 7 * (depth & 1);
    auto run = [&]() {
        Word value = 0;
        require(call(depth, &value) && value == expected, "wrong recursive continuation");
        return value;
    };
    run();
    return measure(settings, [&](Word) { return run(); });
}
