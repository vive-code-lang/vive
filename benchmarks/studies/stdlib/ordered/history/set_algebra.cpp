#include <algorithm>
#include <cstdint>
#include <limits>
#include <memory>
#include <set>
#include <utility>

using Word = std::uint64_t;
struct Key {
    Word rank;
    std::unique_ptr<Word> payload;
    bool operator<(const Key &other) const { return rank < other.rank; }
    Word fold(Word h) const { return (h * 33 + rank) * 33 + *payload; }
};
using Set = std::set<Key>;

static Set build(Word n, Word base, Word step, Word side, bool reverse) {
    Set set;
    for (Word i = 0; i < n; ++i) {
        const Word rank = base + step * (reverse ? n - 1 - i : i);
        set.insert({rank, std::make_unique<Word>(3 * rank + side)});
    }
    return set;
}

enum class Operation { Union, Intersection, Difference, Symmetric };
enum class Strategy { Merge, SearchLeft, SearchRight, Left, ExceptLast, One, Empty };

// std::set has no lazy set-algebra size_hint. This adapter maintains remaining
// element counts and uses the same search/merge and endpoint cases as the Rust API.
class Cursor {
    const Set &left, &right;
    Set::const_iterator a, b;
    Word n, m;
    const Operation op;
    Strategy strategy = Strategy::Merge;

    const Key *take_left() { --n; return &*a++; }
    const Key *take_right() { --m; return &*b++; }

public:
    Cursor(const Set &l, const Set &r, Operation operation)
        : left(l), right(r), a(l.begin()), b(r.begin()), n(l.size()), m(r.size()), op(operation) {
        if (op != Operation::Intersection && op != Operation::Difference) return;
        if (!n || !m || left.rbegin()->rank < b->rank || right.rbegin()->rank < a->rank) {
            strategy = op == Operation::Difference ? Strategy::Left : Strategy::Empty;
        } else if (left.rbegin()->rank == b->rank) {
            strategy = op == Operation::Difference ? Strategy::ExceptLast : Strategy::One;
            if (strategy == Strategy::One) a = std::prev(left.end());
        } else if (right.rbegin()->rank == a->rank) {
            strategy = op == Operation::Difference ? Strategy::Left : Strategy::One;
            if (strategy == Strategy::Left) take_left();
        } else if (n <= m / 16) {
            strategy = Strategy::SearchLeft;
        } else if (op == Operation::Intersection && m <= n / 16) {
            strategy = Strategy::SearchRight;
        }
    }

    std::pair<Word, Word> bounds() const {
        switch (strategy) {
        case Strategy::Empty: return {0, 0};
        case Strategy::One: return {1, 1};
        case Strategy::Left: return {n, n};
        case Strategy::ExceptLast: return {n - 1, n - 1};
        case Strategy::SearchRight: return {0, m};
        case Strategy::SearchLeft:
            if (op == Operation::Intersection) return {0, n};
            break;
        case Strategy::Merge: break;
        }
        switch (op) {
        case Operation::Union: return {std::max(n, m), n + m};
        case Operation::Intersection: return {0, std::min(n, m)};
        case Operation::Difference: return {n > m ? n - m : 0, n};
        case Operation::Symmetric: return {0, n + m};
        }
        std::terminate();
    }

    const Key *next() {
        switch (strategy) {
        case Strategy::Empty: return nullptr;
        case Strategy::One: strategy = Strategy::Empty; return &*a;
        case Strategy::Left: return n ? take_left() : nullptr;
        case Strategy::ExceptLast: return n > 1 ? take_left() : nullptr;
        case Strategy::SearchLeft:
            while (n) {
                const Key *key = take_left();
                if ((right.find(*key) != right.end()) == (op == Operation::Intersection)) return key;
            }
            return nullptr;
        case Strategy::SearchRight:
            while (m) {
                const Key *key = take_right();
                if (left.find(*key) != left.end()) return key;
            }
            return nullptr;
        case Strategy::Merge: break;
        }
        while (n || m) {
            if (op == Operation::Intersection && (!n || !m)) return nullptr;
            if (op == Operation::Difference && !n) return nullptr;
            if (!m || (n && a->rank < b->rank)) {
                const Key *key = take_left();
                if (op != Operation::Intersection) return key;
            } else if (!n || b->rank < a->rank) {
                const Key *key = take_right();
                if (op == Operation::Union || op == Operation::Symmetric) return key;
            } else {
                const Key *key = take_left();
                take_right();
                if (op == Operation::Intersection || op == Operation::Union) return key;
            }
        }
        return nullptr;
    }
};

static Word consume(Cursor &cursor, Word limit) {
    Word h = 7, count = 0;
    const Key *held = nullptr;
    while (count < limit) {
        const Key *key = cursor.next();
        if (!key) {
            if (cursor.next()) std::terminate();
            break;
        }
        if (!held) held = key;
        h = key->fold(h);
        ++count;
    }
    h = h * 33 + (count == limit ? 224 : 225);
    return held ? held->fold(h) : h;
}

static Word hint(Word h, const Cursor &cursor) {
    auto [lower, upper] = cursor.bounds();
    return (h * 33 + lower) * 33 + upper;
}

static Word run(Word n, Word mode, bool query) {
    const Word scenario = query ? mode % 20 / 4 : mode / 5;
    const Word variant = query ? mode % 4 : mode % 5;
    Word left_n = n, right_n = n, left_base = 0, right_base = 1, left_step = 2, right_step = 2;
    if (scenario == 1) right_base = 0;
    if (scenario == 2) { right_n = (n + 31) / 32; right_base = 2; right_step = 64; }
    if (scenario == 3) { left_n = (n + 31) / 32; left_base = 2; left_step = 64; right_base = 0; }
    if (scenario == 4) right_base = query ? 2 * (n - 1) : 2 * n;
    Set left = build(left_n, left_base, left_step, 1, true);
    Set right = build(right_n, right_base, right_step, 2, false);
    if (!query && !variant) return 7;
    Cursor cursor(left, right, static_cast<Operation>(query ? variant : variant - 1));
    if (!query) return consume(cursor, scenario > 4 ? 8 : std::numeric_limits<Word>::max());
    Word h = hint(7, cursor);
    while (const Key *key = cursor.next()) {
        h = key->fold(h);
        if (mode >= 20) h = hint(h, cursor);
    }
    return h;
}

extern "C" bool cpp_scan(Word n, Word mode, Word *out) { *out = run(n, mode, false); return true; }
extern "C" bool cpp_query(Word n, Word mode, Word *out) { *out = run(n, mode, true); return true; }
