// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <cstdint>
#include <future>
#include <thread>
#include <utility>
#include <vector>

using Words = std::vector<std::uint64_t>;
using Grant = std::vector<std::future<Words>>;

extern "C" bool cpp_delegate(std::uint64_t seed, std::uint64_t *out) noexcept {
    try {
        Words words{seed};
        std::promise<Words> data;
        Grant grant;
        grant.push_back(data.get_future());
        std::promise<Grant> courier;
        auto receive_grant = courier.get_future();
        std::thread producer([courier = std::move(courier), data = std::move(data),
                              grant = std::move(grant), words = std::move(words)]() mutable {
            { auto sender = std::move(courier); sender.set_value(std::move(grant)); }
            data.set_value(std::move(words));
        });
        std::uint64_t value = 0;
        try {
            Grant delivered = receive_grant.get();
            auto receiver = std::move(delivered.back());
            delivered.pop_back();
            Words received = receiver.get();
            while (!received.empty()) {
                value ^= received.back();
                received.pop_back();
            }
        } catch (...) {
            producer.join();
            throw;
        }
        producer.join();
        *out = value;
        return true;
    } catch (...) {
        return false;
    }
}
