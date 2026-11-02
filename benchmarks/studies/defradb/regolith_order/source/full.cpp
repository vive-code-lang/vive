#include "byte_views.hpp"

#include <fstream>
#include <iostream>
#include <iterator>
#include <vector>

#ifdef REGOLITH_CLOCK
extern "C" void key_start();
extern "C" void key_stop();
#endif

struct SplitKey {
    Bytes left;
    Bytes user;
    Bytes trailer;
    uint8_t expected;
};

static uint8_t order(const SplitKey& key) {
    auto result = std::strong_ordering::equal;
    if (key.left.size() < 9) {
        size_t common = std::min(key.left.size(), key.user.size());
        result = compare(key.left.first(common), key.user.first(common));
        if (result == 0)
            result = key.left.size() < key.user.size() ? std::strong_ordering::less
                                                     : compare(key.left.subspan(common), key.trailer);
    } else {
        size_t user_size = key.left.size() - 9;
        result = compare(key.left.first(user_size), key.user);
        if (result == 0)
            result = compare(key.left.subspan(user_size), key.trailer);
    }
    return result < 0 ? 0 : result > 0 ? 2 : 1;
}

extern "C" [[gnu::noinline]] void measured_original_pairs(const SplitKey *keys, uint8_t *outputs, size_t count) {
    for (size_t i = 0; i < count; ++i)
        outputs[i] = order(keys[i]);
}

int main(int argc, char **argv) {
    if (argc != 2)
        return 1;
    std::ifstream input(argv[1], std::ios::binary);
    std::vector<uint8_t> bytes((std::istreambuf_iterator<char>(input)), {});
    Bytes rest(bytes);
    std::vector<SplitKey> keys;
    while (!rest.empty()) {
        auto header = rest.first(13);
        rest = rest.subspan(13);
        auto left = rest.first(length(header, 1));
        rest = rest.subspan(left.size());
        auto user = rest.first(length(header, 5));
        rest = rest.subspan(user.size());
        auto trailer = rest.first(length(header, 9));
        rest = rest.subspan(trailer.size());
        keys.push_back({left, user, trailer, header[0]});
    }
    std::vector<uint8_t> outputs(keys.size());
    for (size_t i = 0; i < keys.size(); ++i)
        outputs[i] = order(keys[i]);
    auto matches = [&] {
        return std::equal(outputs.begin(), outputs.end(), keys.begin(),
                          [](uint8_t result, const SplitKey& key) { return result == key.expected; });
    };
    if (!matches())
        return 2;
#ifdef REGOLITH_CLOCK
    key_start();
#endif
    measured_original_pairs(keys.data(), outputs.data(), keys.size());
#ifdef REGOLITH_CLOCK
    key_stop();
#endif
    if (!matches())
        return 3;
    std::cout << keys.size() << " full original comparator calls\n";
}
