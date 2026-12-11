// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_RESULTS_H
#define VIVE_RESULTS_H

#include "vive_abi.h"
#include <bit>
#include <concepts>
#include <optional>
#include <tuple>
#include <type_traits>
#include <utility>

#if __has_cpp_attribute(gnu::always_inline)
#define VV_BORROWED_INLINE [[gnu::always_inline]] static inline
#else
#define VV_BORROWED_INLINE static inline
#endif

namespace vive::borrowed {
template<class T> class slice;

// Only public records with direct floating fields have a native value type.
template<class T> struct native;

namespace detail {
template<class T> struct record_projection;
template<class T> class lender;
template<class T, class D> class result_range;

template<class... Params>
auto last_parameter(bool (*)(Params...)) -> decltype((std::type_identity<Params>{}, ...));

template<class T> auto reference_result(std::type_identity<const T**>) -> const T*;
template<class T> auto reference_result(std::type_identity<lender<slice<T>>>) -> slice<T>;
template<class T, class D>
auto reference_result(std::type_identity<lender<result_range<T,D>>>) -> result_range<T,D>;
template<class S, class R>
auto reference_result(std::type_identity<lender<value_ref<S,R>>>) -> value_ref<S,R>;

template<class T>
using abi_value = std::conditional_t<std::same_as<T, float>, uint32_t,
                  std::conditional_t<std::same_as<T, double>, uint64_t, T>>;

// Default initialization leaves scalars for the worker to write on success.
template<class T> struct output {
  abi_value<T> value;
  output() {}
  template<bool> auto address() noexcept { return &value; }
  decltype(auto) get() {
    if constexpr (std::same_as<T, abi_value<T>>) return (value);
    else return std::bit_cast<T>(value);
  }
};

// Each export specifies its fresh result types. Instantiate tuple construction
// only when a caller collects the results of that export.
template<class T, class... More> struct fresh_values {
  template<bool Typed = false, class Read, class... Args>
  VV_BORROWED_INLINE auto collect(Read read, Args&&... args) {
    auto receive = [&](output<T>&& first, output<More>&&... rest) {
      bool ok = read(std::forward<Args>(args)..., first.template address<Typed>(), rest.template address<Typed>()...);
      if constexpr (sizeof...(More) != 0) {
        using Result = std::optional<std::tuple<T, More...>>;
        return ok ? Result(std::in_place, first.get(), rest.get()...) : std::nullopt;
      } else if constexpr (std::is_pointer_v<T>)
        return ok ? first.value : nullptr;
      else
        return ok ? std::optional{first.get()} : std::nullopt;
    };
    return receive(output<T>{}, output<More>{}...);
  }
};

template<bool FP, class... T>
struct result_values : fresh_values<std::conditional_t<FP, T, abi_value<T>>...> {};

// Only the declaration knows which trailing arguments are fresh results.
// Inline readers own their input checks and take physical result addresses.
template<bool FP, class... Slots>
using slot_values = result_values<FP, std::remove_pointer_t<Slots>...>;

// Linked readers reuse the entry's typed input conversions and loan checks.
// Instantiate a reader only when its public address is selected.
template<auto Read> struct linked { using results = void; };
template<auto Read, class Outputs, class Signature = decltype(Read)> struct linked_reader {};
template<auto Read, class... T, class... A>
struct linked_reader<Read, void(T*...), bool(*)(A...)> : linked<Read> {
  // A named callable preserves array-to-span conversions at the boundary.
  struct call {
    bool operator()(A... xs) const { return Read(std::forward<A>(xs)...); }
  };
  template<bool FP = false, class... Args>
    requires requires (Args&&... args, output<T>&... outputs) {
      call{}(std::forward<Args>(args)..., outputs.template address<true>()...);
    }
  VV_BORROWED_INLINE auto get(Args&&... args) {
    return result_values<FP, T...>::template collect<true>(call{}, std::forward<Args>(args)...);
  }
};

template<auto Read> struct projection : linked_reader<Read, typename linked<Read>::results> {};
} // namespace detail

// One public reference is nullable. Other projections return an optional
// value, or a tuple in declaration order. None extends a lender's lifetime.
template<auto Get, class... Args>
[[nodiscard]] static auto get_if(Args&&... args) {
  using Project = detail::projection<::vive::entry<Get>>;
  if constexpr (requires { Project::get(std::forward<Args>(args)...); }) {
    return Project::get(std::forward<Args>(args)...);
  } else {
    // The caller can still supply earlier outputs and request the last loan.
    using Ref = decltype(detail::reference_result(detail::last_parameter(Get)));
    if constexpr (std::is_pointer_v<Ref>) {
      Ref result;
      return ::vive::entry<Get>(std::forward<Args>(args)..., &result) ? result : nullptr;
    } else {
      std::optional<Ref> result(std::in_place);
      if (!::vive::entry<Get>(std::forward<Args>(args)..., *result)) result.reset();
      return result;
    }
  }
}

template<class T> requires requires { sizeof(native<T>); }
[[nodiscard]] T bits(const native<T>& value) noexcept {
  return detail::record_projection<T>::template convert<T>(value);
}

namespace detail {
struct native_values {
  template<class T> requires requires { sizeof(native<T>); }
  [[nodiscard]] native<T> operator()(const T& record) const noexcept {
    return record_projection<T>::template convert<native<T>>(record);
  }
};
template<class P, size_t I>
constexpr unsigned float_width() {
  if constexpr (requires { P::floats; })
    if (I < std::extent_v<decltype(P::floats)>) return P::floats[I];
  return 0;
}

template<unsigned Width, class T>
  requires (Width ? std::same_as<std::remove_cvref_t<T>, std::conditional_t<Width == 64, double, float>>
                  : !std::is_floating_point_v<std::remove_cvref_t<T>>)
constexpr decltype(auto) numeric_input(T&& value) noexcept {
  if constexpr (Width == 0) return std::forward<T>(value);
  else return std::bit_cast<abi_value<std::remove_cvref_t<T>>>(value);
}

template<class P, size_t... I, class... Args>
  requires requires(Args&&... xs) { P::template get<true>(numeric_input<float_width<P, I>()>(std::forward<Args>(xs))...); }
VV_BORROWED_INLINE auto numeric_get(std::index_sequence<I...>, Args&&... args) {
  return P::template get<true>(numeric_input<float_width<P, I>()>(std::forward<Args>(args))...);
}
} // namespace detail

inline constexpr detail::native_values values{};
// A mismatch must never select the raw ABI overload.
template<auto Get, class... Args>
void get_if(detail::native_values, Args&&...) = delete;

// Collect every fresh result with native scalar f32 and f64 values. The
// signature determines their positions. Ranges, records and loans stay typed.
template<auto Get, class... Args>
  requires requires(Args&&... xs) {
    detail::numeric_get<detail::projection<::vive::entry<Get>>>(
        std::index_sequence_for<Args...>{}, std::forward<Args>(xs)...);
  }
[[nodiscard]] static auto get_if(detail::native_values, Args&&... args) {
  return detail::numeric_get<detail::projection<::vive::entry<Get>>>(
      std::index_sequence_for<Args...>{}, std::forward<Args>(args)...);
}
} // namespace vive::borrowed
#endif
