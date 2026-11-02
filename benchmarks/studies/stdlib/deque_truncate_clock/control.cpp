#include <array>
#include <cstdint>
#include <algorithm>
#include <bit>
#include <memory>


using Word = std::uint64_t;
using Pair = std::array<Word, 2>;

template<class Make, class Tag, class Visit>
static Word lifecycle(Word n, Word mode, Make make, Tag tag, Visit visit) {
    using Value = decltype(make(Word{}));
    const Word capacity = std::bit_ceil(std::max<Word>(1, n));
    const Word mask = capacity - 1;
    std::allocator<Value> allocator;
    Value* const storage = allocator.allocate(capacity);
    Word head = 0, length = 0;
    auto fill = [&](Word count, Word base, Word front) {
        for (Word i = 0; i < count; ++i) {
            const Word value = (base + i) * 2654435761ULL + 97;
            Word pos = (head + length) & mask;
            if (i < front) {
                head = (head - 1) & mask;
                pos = head;
            }
            std::construct_at(storage + pos, make(value));
            ++length;
        }
    };
    fill(n, 0, mode == 0 || mode == 2 ? 0 : n / 4);
    Word keep = length;
    if (mode == 2 || mode == 3 || mode == 5)
        keep = n / 2;
    else if (mode == 4 || mode == 6)
        keep = 0;
    for (Word i = keep; i < length; ++i)
        std::destroy_at(storage + ((head + i) & mask));
    length = keep;
    if (length == 0)
        head = 0;
    Word digest = 7 * 33 + length;
    const Word extra = mode == 5 ? n - n / 2 : mode == 6 ? n : 0;
    fill(extra, n, 0);
    for (Word i = 0; i < length; ++i) {
        Value& value = storage[(head + i) & mask];
        visit(value);
        digest = digest * 33 + tag(value);
        std::destroy_at(&value);
    }
    allocator.deallocate(storage, capacity);
    return digest;
}

extern "C" bool run_suffix_word(Word n, Word mode, Word* out) {
    *out = lifecycle(n, mode, [](Word x) { return x; }, [](Word x) { return x; }, [](Word) {});
    return true;
}

extern "C" bool run_suffix_owner(Word n, Word mode, Word* out) {
#ifdef FIXED_OWNER
    auto make = [](Word x) { return std::make_unique<Pair>(Pair{x, x ^ 90}); };
    auto tag = [](const auto& x) { return (*x)[0]; };
#else
    struct Slice {
        std::unique_ptr<Pair> data;
        std::size_t length;
    };
    auto make = [](Word x) { return Slice{std::make_unique<Pair>(Pair{x, x ^ 90}), 2}; };
    auto tag = [](const Slice& x) { return (*x.data)[0]; };
#endif
    *out = lifecycle(n, mode, make, tag, [](const auto&) {});
    return true;
}

#ifdef CHECK_SETTLEMENT
struct Settled {
    Word* values = nullptr;
    Word* count = nullptr;
    void operator()(Pair* p) const {
        values[2 * *count] = (*p)[0];
        values[2 * *count + 1] = (*p)[1];
        ++*count;
        delete p;
    }
};

extern "C" Word check_suffix_owner(Word n, Word mode, Word* kept, Word* closed, Word* counts) {
    counts[0] = counts[1] = 0;
    auto make = [&](Word x) {
        return std::unique_ptr<Pair, Settled>(new Pair{x, x ^ 90}, Settled{closed, counts + 1});
    };
    auto visit = [&](const auto& x) {
        kept[2 * counts[0]] = (*x)[0];
        kept[2 * counts[0] + 1] = (*x)[1];
        ++counts[0];
    };
    return lifecycle(n, mode, make, [](const auto& x) { return (*x)[0]; }, visit);
}
#endif
