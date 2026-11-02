#include "bench.hpp"
#include "views.hpp"
#include <algorithm>
#include <vector>

using namespace format;
using Kernel = bool (*)(const Byte *, std::size_t, Byte *, std::size_t,
                        Word, Word *, Word *, Word *);

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    const auto field = reinterpret_cast<Kernel>(symbol);
    const bool key = settings.shape == "key";
    std::vector<Byte> source(key ? 40001 : 46001, key ? 'k' : 'v');
    std::vector<Byte> destination(key ? 32 : 1024, 0xa5);
    source.back() = 0;

    constexpr std::size_t window = 32768;
    Word consumed = ~Word{0}, stored = 0, ended = ~Word{0};
    auto read_window = [&](std::size_t start, std::size_t length) {
        return field(source.data() + start, length, destination.data(), destination.size(),
                     stored, &consumed, &stored, &ended);
    };
    auto scan = [&] {
        stored = 0;
        return read_window(0, window) && read_window(window, source.size() - window);
    };

    require(read_window(0, window) && consumed == window && stored == destination.size() - 1 &&
            ended == 0 && destination.back() == 0xa5, "CAF metadata first window");
    require(read_window(window, source.size() - window) && consumed == source.size() - window &&
            stored == destination.size() - 1 && ended == 1 && destination.back() == 0,
            "CAF metadata terminating window");
    require(std::all_of(destination.begin(), destination.end() - 1,
                        [&](Byte b) { return b == source.front(); }), "CAF metadata retained text");
    return measure(settings, [&](Word) { return scan() + consumed + stored + ended + destination.front(); });
}
