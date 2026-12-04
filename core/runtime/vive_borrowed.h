// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_BORROWED_H
#define VIVE_BORROWED_H

#include <span>
#include <stdint.h>
#include <type_traits>
#include <utility>

#if __has_cpp_attribute(gnu::always_inline)
#define VV_BORROWED_INLINE [[gnu::always_inline]] static inline
#else
#define VV_BORROWED_INLINE static inline
#endif

namespace vive::borrowed::detail {

// The C element type determines write access. To edit another element
// type's representation, the caller must expose a writable byte span.
template<class Octet>
class bytes {
  std::span<Octet> view_;

public:
  bytes() = default;
  template<class R> requires std::is_constructible_v<std::span<Octet>, R&&>
  bytes(R&& r) : view_(std::forward<R>(r)) {}

  template<class B, std::size_t N>
    requires (std::is_same_v<B, std::byte> ||
              (std::is_same_v<B, const std::byte> && std::is_const_v<Octet>))
  bytes(std::span<B, N> s) noexcept
    : view_(reinterpret_cast<Octet*>(s.data()), s.size()) {}

  template<class R> requires (std::is_const_v<Octet> &&
                              std::is_constructible_v<std::span<const char>, const R&>)
  bytes(const R& r) : bytes(std::as_bytes(std::span<const char>(r))) {}

  auto data() const noexcept { return view_.data(); }
  auto size() const noexcept { return view_.size(); }
};

}
#endif
