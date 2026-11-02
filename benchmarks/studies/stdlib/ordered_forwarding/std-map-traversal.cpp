#include <cassert>
#include <cstddef>
#include <cstdint>
#include <map>

using Map = std::map<std::uint64_t, std::uint64_t>;

struct Cursor {
    Map::const_iterator front;
    Map::const_iterator back;
    std::size_t remaining;

    std::uint64_t read(std::uint8_t operation) {
        if (remaining == 0) return 0;
        auto current = operation & 1 ? --back : front++;
        --remaining;
#ifdef VIVE_TREE_VALUES
        auto item = current->second << 32;
#else
        auto item = current->first << 16;
#endif
        return (UINT64_C(1) << 63) | item | remaining;
    }
};

static void write_frame(std::uint8_t *out, std::uint64_t word) {
    for (unsigned i = 0; i < 8; ++i) out[i] = static_cast<std::uint8_t>(word >> (8*i));
}

extern "C" void *phase_prepare(const std::uint8_t *keys, std::size_t count) {
    auto *map = new Map;
    for (std::size_t i = 0; i < count; ++i) {
        auto key = static_cast<std::uint64_t>(keys[i]);
        map->insert_or_assign(key, key ^ 90);
    }
    return map;
}

extern "C" bool phase_run(const void *state, const std::uint8_t *plan, std::size_t count,
                          std::uint64_t fork, std::uint8_t *out, std::size_t capacity,
                          std::uint64_t *written) {
    assert(fork <= count && capacity == 8*(count + 1));
    const auto &map = *static_cast<const Map *>(state);
    Cursor original{map.begin(), map.end(), map.size()};
    write_frame(out, 1);
    std::size_t i = 0;
    for (; i < fork; ++i) write_frame(out + 8*(i+1), original.read(plan[i]));
    Cursor copy = original;
    for (; i < count; ++i) {
        auto &cursor = plan[i] & 2 ? copy : original;
        write_frame(out + 8*(i+1), cursor.read(plan[i]));
    }
    *written = capacity;
    return true;
}

extern "C" void phase_drop(void *state) {
    delete static_cast<Map *>(state);
}
