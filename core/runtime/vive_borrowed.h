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

namespace vive::detail {
struct bound_access {
  template<class Site>
  static auto const& frame(const Site& site) noexcept { return site.frame_; }
};
}

namespace vive::borrowed {
namespace detail {

template<class T> struct watched { T value; };

template<class T> T&& argument(T&& arg) noexcept { return std::forward<T>(arg); }
template<class T> T argument(watched<T> arg) noexcept { return arg.value; }

template<class U> using operand = decltype(detail::argument(std::declval<U>()));
template<class U, class T> concept bindable =
    std::is_convertible_v<operand<U&>, T> &&
    (std::is_pointer_v<T> || std::ranges::borrowed_range<operand<U>>);

template<class T, class Saved> bool changed(const T&, const Saved&) noexcept { return false; }

template<class T, class Saved> bool changed(watched<T> arg, const Saved& saved) noexcept {
  if constexpr (std::is_pointer_v<T>)
    return arg.value != saved;
  else
    return arg.value.size() != saved.len || static_cast<const void*>(arg.value.data()) != saved.data;
}
}

// Compare the current address and extent to the ones saved by bind.
template<class T> requires (std::is_pointer_v<std::remove_cvref_t<T>> || std::ranges::borrowed_range<T>)
auto watch(T&& input) {
  if constexpr (std::is_pointer_v<std::remove_cvref_t<T>>)
    return detail::watched{input};
  else
    return detail::watched{std::span{std::forward<T>(input)}};
}
}
#endif
