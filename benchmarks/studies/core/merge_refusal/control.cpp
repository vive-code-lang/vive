#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <span>

struct Record {
    std::uint64_t key;
    std::uint64_t *data;
    std::size_t length;
};

extern "C" int call_merge(void *records, std::size_t record_count,
                          std::uint64_t *input, std::size_t input_count,
                          std::uint64_t *output, std::size_t output_count,
                          std::uint64_t first, std::uint64_t middle, std::uint64_t end) {
    std::span<const Record> rows(static_cast<const Record *>(records), record_count);
    std::span<const std::uint64_t> source(input, input_count);
    std::span<std::uint64_t> destination(output, output_count);
    auto left = first;
    auto right = middle;
    auto written = first;
    const auto left_limit = std::min(middle, std::uint64_t(source.size()));
    const auto right_limit = std::min(end, std::uint64_t(source.size()));
    if (left < left_limit && right < right_limit && written < destination.size()) {
        auto a = source[left];
        auto b = source[right];
        if (a >= rows.size() || b >= rows.size())
            return 0;
        auto left_key = rows[a].key;
        auto right_key = rows[b].key;
        for (;;) {
            if (left_key <= right_key) {
                destination[written++] = a;
                if (++left == left_limit || written == destination.size())
                    break;
                a = source[left];
                if (a >= rows.size())
                    return 0;
                left_key = rows[a].key;
            } else {
                destination[written++] = b;
                if (++right == right_limit || written == destination.size())
                    break;
                b = source[right];
                if (b >= rows.size())
                    return 0;
                right_key = rows[b].key;
            }
        }
    }
    if (left < middle && right < end)
        return 0;
    const auto start = left < middle ? left : right;
    const auto stop = left < middle ? middle : end;
    if (start >= stop)
        return 1;
    if (start >= source.size() || written >= destination.size())
        return 0;
    const auto count = std::min({stop-start, std::uint64_t(source.size())-start,
                                std::uint64_t(destination.size())-written});
    std::copy_n(source.data()+start, count, destination.data()+written);
    return count == stop-start;
}
