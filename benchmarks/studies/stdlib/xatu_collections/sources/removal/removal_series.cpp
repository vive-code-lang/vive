#include <array>
#include <cstdint>
#include <functional>
#include <memory>
#include <string>
#include <string_view>
#include <unordered_map>

using Word = std::uint64_t;
using Bytes = std::string_view;
extern "C" bool map_removal_mark(Word edge);

struct ByteHash {
    using is_transparent = void;
    std::size_t operator()(Bytes key) const noexcept { return std::hash<Bytes>{}(key); }
};

static Bytes next_key(Bytes &wire) {
    auto length = static_cast<unsigned char>(wire.front());
    Bytes key = wire.substr(1, length);
    wire.remove_prefix(1 + length);
    return key;
}

extern "C" bool vive_removal_series(const std::uint8_t *keys, std::size_t key_bytes,
                                    const std::uint8_t *queries, std::size_t query_bytes,
                                    Word reserve, Word *digest) {
    std::unordered_map<std::string, std::unique_ptr<std::array<Word, 2>>, ByteHash, std::equal_to<>> map;
    map.reserve(reserve);
    Bytes input(reinterpret_cast<const char *>(keys), key_bytes);
    for (Word id = 0; !input.empty(); ++id) {
        auto value = std::make_unique<std::array<Word, 2>>(std::array<Word, 2>{id, id ^ 90});
        map.try_emplace(std::string(next_key(input)), std::move(value));
    }
    Word h = 7;
    Bytes requests(reinterpret_cast<const char *>(queries), query_bytes);
    map_removal_mark(1);
    while (!requests.empty()) {
        auto hit = map.find(next_key(requests));
        if (hit == map.end()) {
            h = h * 33 + 257;
            continue;
        }
        auto value = std::move(hit->second);
        map.erase(hit);
        h = (h * 33 + (*value)[0]) * 33 + (*value)[1];
    }
    map_removal_mark(2);
    *digest = h * 33 + map.size();
    return true;
}
