#include <bit>
#include <charconv>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <memory>
#include <span>
#include <stdexcept>
#include <string_view>
#include <thread>
#include <vector>

// The three hosts serialize little-endian uint32_t words on x86-64.
static_assert(std::endian::native == std::endian::little);
extern "C" uint32_t colang_index(const uint8_t *, size_t, size_t *, size_t, size_t *, size_t *);

struct Job {
    std::span<const uint8_t> packet;
    size_t capacity, first, written, stop;
    uint32_t status;
};

static size_t positive(std::string_view text) {
    size_t n;
    auto [end, ec] = std::from_chars(text.data(), text.data() + text.size(), n);
    if (ec != std::errc{} || end != text.data() + text.size() || n == 0)
        throw std::runtime_error("expected a positive integer");
    return n;
}

static uint32_t word(std::span<const uint8_t> &input) {
    if (input.size() < 4) throw std::runtime_error("truncated batch header");
    uint32_t value;
    std::memcpy(&value, input.data(), 4);
    input = input.subspan(4);
    return value;
}

int main(int argc, char **argv) try {
    if (argc != 5) throw std::runtime_error("usage: indexer INPUT OUTPUT WORKERS PASSES");
    const size_t workers = positive(argv[3]), passes = positive(argv[4]);
    std::ifstream file(argv[1], std::ios::binary | std::ios::ate);
    file.exceptions(std::ios::badbit | std::ios::failbit);
    const size_t bytes = file.tellg();
    auto image = std::make_unique_for_overwrite<uint8_t[]>(bytes);
    file.seekg(0).read(reinterpret_cast<char *>(image.get()), bytes);
    file.close();
    std::span<const uint8_t> input(image.get(), bytes);
    const size_t count = word(input);
    if (count && passes > SIZE_MAX / count) throw std::runtime_error("call count overflow");
    std::vector<Job> jobs;
    jobs.reserve(count);
    size_t slots = 0;
    for (size_t i = 0; i < count; ++i) {
        const auto n = word(input), capacity = word(input);
        if (n > input.size()) throw std::runtime_error("truncated packet");
        jobs.push_back({input.first(n), capacity, slots, 0, 0, 0});
        input = input.subspan(n);
        slots += capacity;
    }
    if (!input.empty()) throw std::runtime_error("bytes after last packet");
    auto scratch = std::make_unique_for_overwrite<size_t[]>(slots);
    auto process = [&](size_t worker) {
        for (size_t pass = 0; pass < passes; ++pass) {
            for (size_t i = worker; i < jobs.size(); i += workers) {
                auto &j = jobs[i];
                j.status = colang_index(j.packet.data(), j.packet.size(), scratch.get() + j.first,
                                        j.capacity, &j.written, &j.stop);
            }
        }
    };
    std::vector<std::jthread> children;
    children.reserve(workers - 1);
    auto start = std::chrono::steady_clock::now();
    for (size_t w = 1; w < workers; ++w) children.emplace_back(process, w);
    process(0);
    for (auto &child : children) child.join();
    const auto elapsed = std::chrono::steady_clock::now() - start;

    size_t entries = 0;
    for (auto &j : jobs) entries += j.written;
    const size_t words = 1 + 3 * count + entries;
    auto output = std::make_unique_for_overwrite<uint32_t[]>(words);
    auto *next = output.get();
    *next++ = count;
    for (auto &j : jobs) {
        *next++ = j.status;
        *next++ = j.written;
        *next++ = j.stop;
        for (size_t k = 0; k < j.written; ++k) *next++ = scratch[j.first + k];
    }
    std::ofstream out(argv[2], std::ios::binary);
    out.exceptions(std::ios::badbit | std::ios::failbit);
    out.write(reinterpret_cast<const char *>(output.get()), words * sizeof(uint32_t));
    out.close();
    auto ns = std::chrono::duration_cast<std::chrono::nanoseconds>(elapsed).count();
    if (std::printf("%lld %zu %zu\n", static_cast<long long>(ns), count * passes, entries) < 0 ||
        std::fclose(stdout)) throw std::runtime_error("writing timing result failed");
} catch (const std::exception &e) {
    std::fprintf(stderr, "%s\n", e.what());
    return 1;
}
