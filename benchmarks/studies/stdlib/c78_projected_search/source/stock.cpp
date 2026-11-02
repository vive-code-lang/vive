#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <memory>
#include <vector>

using Word = std::uint64_t;
struct Resident {
    std::unique_ptr<Word[]> payload;
    std::size_t length;

    Word projected_key() const {
        if (length == 0) std::abort();
        return payload[0] >> 1;
    }
};
using Rows = std::vector<Resident>;
static_assert(sizeof(Resident) == 2 * sizeof(Word));

extern "C" void *prepare_query(std::size_t n) {
    auto rows = std::make_unique<Rows>();
    rows->reserve(n);
    for (std::size_t i = 0; i < n; ++i) {
        auto payload = std::make_unique<Word[]>(2);
        payload[0] = 4 * (i / 4);
        payload[1] = i;
        rows->push_back({std::move(payload), 2});
    }
    return rows.release();
}

extern "C" Word run_query(const void *state, Word needle) {
    const auto& rows = *static_cast<const Rows *>(state);
    const auto upper = std::upper_bound(rows.begin(), rows.end(), needle,
        [](Word key, const Resident& row) { return key < row.projected_key(); });
    if (upper != rows.begin() && (upper - 1)->projected_key() == needle)
        return 2 * static_cast<Word>(upper - rows.begin() - 1) + 1;
    return 2 * static_cast<Word>(upper - rows.begin());
}

extern "C" void drop_query(void *state) {
    delete static_cast<Rows *>(state);
}
