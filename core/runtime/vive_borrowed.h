// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_BORROWED_H
#define VIVE_BORROWED_H

#include <span>
#include <stdint.h>

#if __has_cpp_attribute(gnu::always_inline)
#define VV_BORROWED_INLINE [[gnu::always_inline]] static inline
#else
#define VV_BORROWED_INLINE static inline
#endif

namespace vive::borrowed::detail {

// Only byte inputs may also borrow character storage. The conversion
// retains the original extent, including any embedded zeros.
class bytes {
  std::span<const uint8_t> view_;

public:
  bytes() = default;
  template<class R> requires requires(const R& r) { std::span<const uint8_t>(r); }
  bytes(const R& r) : view_(r) {}

  template<std::size_t N>
  bytes(std::span<const std::byte, N> s) noexcept
    : view_(reinterpret_cast<const uint8_t*>(s.data()), s.size()) {}

  template<class R> requires requires(const R& r) { std::span<const char>(r); }
  bytes(const R& r) : bytes(std::as_bytes(std::span<const char>(r))) {}

  auto data() const noexcept { return view_.data(); }
  auto size() const noexcept { return view_.size(); }
};

}
#endif
