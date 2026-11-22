// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <algorithm>
#include <array>
#include <atomic>
#include <cerrno>
#include <charconv>
#include <csignal>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <functional>
#include <mutex>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>
#include <system_error>
#include <thread>
#include <unordered_map>
#include <vector>

#include <fcntl.h>
#include <netinet/in.h>
#include <poll.h>
#include <sys/file.h>
#include <sys/socket.h>
#include <unistd.h>

namespace {
using Byte = uint8_t;
using Bytes = std::span<const Byte>;
using Buffer = std::span<Byte>;
constexpr size_t max_log = 16 + 2 * UINT16_MAX + 4;

void check(int rc) {
    if (rc == -1) throw std::system_error(errno, std::generic_category());
}

struct Descriptor {
    int fd;
    explicit Descriptor(int n) : fd(n) { check(n); }
    Descriptor(const Descriptor &) = delete;
    Descriptor &operator=(const Descriptor &) = delete;
    ~Descriptor() { close(fd); }
};

bool sync_file(int fd) {
    while (fsync(fd) == -1) if (errno != EINTR) return false;
    return true;
}

bool write_all(int fd, Bytes bytes) {
    while (!bytes.empty()) {
        ssize_t n = write(fd, bytes.data(), bytes.size());
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) return false;
        bytes = bytes.subspan(n);
    }
    return true;
}

size_t read_log(int fd, Buffer bytes) {
    size_t offset = 0;
    while (offset < bytes.size()) {
        ssize_t n = read(fd, bytes.data() + offset, bytes.size() - offset);
        if (n < 0 && errno == EINTR) continue;
        if (n < 0) check(-1);
        if (!n) break;
        offset += n;
    }
    return offset;
}

template<class T> T get(const Byte *p) {
    T value = 0;
    for (unsigned i = 0; i < sizeof(T); ++i) value |= T(p[i]) << (8 * i);
    return value;
}

template<class T> void put(Byte *p, T value) {
    for (unsigned i = 0; i < sizeof(T); ++i) p[i] = Byte(value >> (8 * i));
}

uint32_t crc32(Bytes bytes) {
    static constexpr auto table = [] {
        std::array<uint32_t, 256> t{};
        for (uint32_t i = 0; i < t.size(); ++i) {
            uint32_t c = i;
            for (int bit = 0; bit < 8; ++bit)
                c = (c >> 1) ^ (c & 1 ? 0xedb88320u : 0);
            t[i] = c;
        }
        return t;
    }();
    uint32_t crc = UINT32_MAX;
    for (Byte b : bytes) crc = table[Byte(crc ^ b)] ^ (crc >> 8);
    return ~crc;
}

bool utf8(std::string_view s) {
    size_t i = 0;
    while (i < s.size()) {
        Byte c = s[i++];
        if (c < 0x80) continue;
        if (c < 0xc2 || c > 0xf4) return false;
        unsigned tails = c < 0xe0 ? 1 : c < 0xf0 ? 2 : 3;
        if (s.size() - i < tails) return false;
        Byte next = s[i];
        if ((c == 0xe0 && next < 0xa0) || (c == 0xed && next >= 0xa0) ||
            (c == 0xf0 && next < 0x90) || (c == 0xf4 && next >= 0x90)) return false;
        while (tails--) if ((Byte(s[i++]) & 0xc0) != 0x80) return false;
    }
    return true;
}

struct Request {
    Byte op;
    std::string_view key;
    Bytes value;

    // Both network requests and journal records keep the payload at offset 16.
    bool parse(Bytes buf) {
        op = buf[3];
        auto k = get<uint16_t>(buf.data()+4);
        auto v = get<uint16_t>(buf.data()+6);
        if (buf[0] != 'V' || buf[1] != 'K' || buf[2] != 1 || op < 1 || op > 4 ||
            (op != 2 && v) || (op == 4 && k)) return false;
        key = {reinterpret_cast<const char *>(buf.data()+16), k};
        value = buf.subspan(16+k, v);
        return true;
    }

    bool mutation() const { return op == 2 || op == 3; }
    size_t end() const { return 16 + key.size() + value.size(); }
};

struct Row {
    uint64_t revision;
    std::vector<Byte> value;
};

struct KeyHash {
    using is_transparent = void;
    size_t operator()(std::string_view key) const { return std::hash<std::string_view>{}(key); }
};

using Index = std::unordered_map<std::string, Row, KeyHash, std::equal_to<>>;

struct Reply {
    uint16_t status;
    uint16_t size = 0;
    uint64_t revision = 0;
};

class Store {
    Descriptor log;
    Index rows;
    uint64_t revision = 0;

    void apply(const Request &r, Index::iterator it) {
        ++revision;
        if (r.op == 3) {
            rows.erase(it);
        } else {
            if (it == rows.end()) it = rows.try_emplace(std::string(r.key)).first;
            it->second.revision = revision;
            it->second.value.assign(r.value.begin(), r.value.end());
        }
    }

    void replay() {
        std::array<Byte, max_log> scratch;
        Buffer data = scratch;
        off_t offset = 0;
        for (;;) {
            size_t n = read_log(log.fd, data.first(16));
            if (!n) return;
            if (n < 16) break;
            Request r;
            if (!r.parse(data) || !r.mutation() ||
                get<uint64_t>(data.data()) != ~get<uint64_t>(data.data()+8))
                throw std::runtime_error("invalid journal header");
            Buffer body = data.subspan(16, r.end() + 4 - 16);
            if (read_log(log.fd, body) != body.size()) break;
            if (!utf8(r.key) || crc32(data.first(r.end())) != get<uint32_t>(data.data()+r.end()))
                throw std::runtime_error("invalid journal entry");
            auto it = rows.find(r.key);
            if (it == rows.end() && r.op == 3) throw std::runtime_error("delete of absent key");
            apply(r, it);
            offset += r.end() + 4;
        }
        check(ftruncate(log.fd, offset));
        if (lseek(log.fd, offset, SEEK_SET) < 0 || !sync_file(log.fd)) check(-1);
    }

public:
    explicit Store(const std::filesystem::path &path)
        : log(open(path.c_str(), O_RDWR | O_CREAT | O_CLOEXEC, 0666)) {
        check(flock(log.fd, LOCK_EX | LOCK_NB));
        auto parent = path.has_parent_path() ? path.parent_path() : ".";
        Descriptor dir(open(parent.c_str(), O_RDONLY | O_DIRECTORY | O_CLOEXEC));
        if (!sync_file(log.fd) || !sync_file(dir.fd)) check(-1);
        replay();
    }

    Reply execute(const Request &r, Bytes data, Buffer dst) {
        auto it = rows.find(r.key);
        if (r.op != 2 && it == rows.end()) return {1};
        if (r.op == 1) {
            const Row &row = it->second;
            std::copy(row.value.begin(), row.value.end(), dst.begin());
            return {0, uint16_t(row.value.size()), row.revision};
        }
        if (!write_all(log.fd, data.first(r.end()+4)) || !sync_file(log.fd)) return {3};
        apply(r, it);
        return {0, 0, revision};
    }
};

class Server {
    Store store;
    std::mutex mutex;
    Descriptor listener;
    enum State { running, stopped, failed };
    std::atomic<State> state{running};

    bool ready(int fd) const {
        pollfd p{fd, POLLIN, 0};
        while (state.load() == running) {
            int result = poll(&p, 1, 100);
            if (result > 0) return true;
            if (result < 0 && errno != EINTR) check(-1);
        }
        return false;
    }

    bool receive(int fd, Buffer dst) const {
        while (!dst.empty()) {
            if (!ready(fd)) return false;
            ssize_t n = read(fd, dst.data(), dst.size());
            if (n < 0 && errno == EINTR) continue;
            if (n <= 0) return false;
            dst = dst.subspan(n);
        }
        return true;
    }

    void serve(int fd, Buffer data, Buffer output) {
        if (fcntl(fd, F_SETFL, 0) < 0) return;
        constexpr std::array<Byte, 12> bad{2};
        while (receive(fd, data.first(8))) {
            Request r;
            if (!r.parse(data)) { write_all(fd, bad); return; }
            if (!receive(fd, data.subspan(16, r.end()-16))) return;
            if (!utf8(r.key)) { write_all(fd, bad); return; }
            if (r.mutation()) {
                put(data.data()+8, ~get<uint64_t>(data.data()));
                put(data.data()+r.end(), crc32(data.first(r.end())));
            }
            Reply reply{0};
            {
                std::lock_guard guard(mutex);
                if (state.load() != running) return;
                if (r.op == 4) {
                    State active = running;
                    state.compare_exchange_strong(active, stopped);
                } else {
                    reply = store.execute(r, data, output.subspan(12));
                    if (reply.status == 3) state.store(failed);
                }
            }
            put(output.data(), reply.status);
            put(output.data()+2, reply.size);
            put(output.data()+4, reply.revision);
            if (!write_all(fd, output.first(12+reply.size))) return;
        }
    }

    void worker() {
        try {
            std::array<Byte, max_log> data;
            std::array<Byte, 12+UINT16_MAX> output;
            while (ready(listener.fd)) {
                int fd = accept(listener.fd, nullptr, nullptr);
                if (fd < 0 && (errno == EINTR || errno == EAGAIN || errno == ECONNABORTED)) continue;
                Descriptor client(fd);
                serve(fd, data, output);
            }
        } catch (const std::exception &e) {
            state.store(failed);
            std::fprintf(stderr, "%s\n", e.what());
        }
    }

public:
    Server(const char *path, uint16_t port) : store(path), listener(socket(AF_INET, SOCK_STREAM, 0)) {
        sockaddr_in addr{};
        addr.sin_family = AF_INET;
        addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
        addr.sin_port = htons(port);
        auto p = reinterpret_cast<sockaddr *>(&addr);
        int yes = 1;
        check(setsockopt(listener.fd, SOL_SOCKET, SO_REUSEADDR, &yes, sizeof yes));
        check(fcntl(listener.fd, F_SETFL, O_NONBLOCK));
        check(bind(listener.fd, p, sizeof addr));
        check(listen(listener.fd, SOMAXCONN));
        socklen_t size = sizeof addr;
        check(getsockname(listener.fd, p, &size));
        std::printf("%u\n", unsigned(ntohs(addr.sin_port)));
        check(std::fflush(stdout));
    }

    int run(size_t count) {
        std::vector<std::thread> workers;
        try {
            for (size_t i = 1; i < count; ++i) workers.emplace_back(&Server::worker, this);
            worker();
        } catch (const std::exception &e) {
            state.store(failed);
            std::fprintf(stderr, "%s\n", e.what());
        }
        for (auto &t : workers) t.join();
        return state.load() == failed;
    }
};

size_t number(std::string_view str) {
    size_t n;
    auto end = str.data() + str.size();
    auto result = std::from_chars(str.data(), end, n);
    if (result.ec != std::errc{} || result.ptr != end) throw std::runtime_error("invalid number");
    return n;
}
} // namespace

int main(int argc, char **argv) {
    if (argc != 4) return 1;
    std::signal(SIGPIPE, SIG_IGN);
    try {
        size_t port = number(argv[2]), workers = number(argv[3]);
        if (port > UINT16_MAX || !workers) return 1;
        return Server(argv[1], uint16_t(port)).run(workers);
    } catch (const std::exception &e) {
        std::fprintf(stderr, "%s\n", e.what());
        return 1;
    }
}
