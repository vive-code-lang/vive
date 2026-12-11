// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_SPANS_H
#define VIVE_SPANS_H

#include "vive_results.h"
#include <cstddef>
#include <ranges>
#include <span>
#include <type_traits>
#include <utility>

namespace vive::borrowed {
namespace detail {
// The C element type determines write access. To edit another element
// type's representation, the caller must expose a writable byte span.
template<class Octet>
class bytes {
  std::span<Octet> view_;

public:
  bytes() = default;
  bytes(Octet* data, std::size_t count) : view_(data, count) {}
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
} // namespace detail

// Expose the full object representation with the element's mutability.
template<std::ranges::contiguous_range R>
  requires (std::ranges::borrowed_range<R> && std::ranges::sized_range<R> &&
            std::is_trivially_copyable_v<std::ranges::range_value_t<R>> &&
            !std::is_volatile_v<std::remove_reference_t<std::ranges::range_reference_t<R>>>)
auto bytes(R&& storage) {
  const auto view = std::span{storage};
  if constexpr (std::is_const_v<typename decltype(view)::element_type>)
    return std::as_bytes(view);
  else
    return std::as_writable_bytes(view);
}
} // namespace vive::borrowed
#endif
