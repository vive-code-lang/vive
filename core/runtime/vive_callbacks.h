// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_CALLBACKS_H
#define VIVE_CALLBACKS_H

#include <array>
#include <exception>
#include <stddef.h>
#include <stdint.h>
#include <memory>
#include <optional>
#include <span>
#include <string_view>
#include <tuple>
#include <type_traits>
#include <utility>

namespace vive {
// Generated for each open interface. Aliases follow the table's call_* names.
template<class Interface> struct returns;
template<class Interface> struct methods;
}

namespace vive::borrowed::detail {

// Keep the declared width, signedness and pointer qualification at the ABI.
template<size_t I, class T, class Pack>
decltype(auto) operand_at(Pack& args) noexcept {
  static_assert(std::is_same_v<T, std::remove_cvref_t<decltype(std::get<I>(args))>>,
                "host method and Vive argument types differ");
  return std::get<I>(args);
}

template<class T> struct parameter {
  static constexpr size_t width = 1;
  template<size_t I> static decltype(auto) read(auto& args) noexcept {
    if constexpr (std::is_lvalue_reference_v<T>) return *operand_at<I, std::add_pointer_t<T>>(args);
    else return operand_at<I, T>(args);
  }
  template<size_t I> static void write(auto& args, T value) noexcept {
    if constexpr (std::is_lvalue_reference_v<T>)
      *operand_at<I, std::add_pointer_t<T>*>(args) = std::addressof(value);
    else *operand_at<I, T*>(args) = value;
  }
};

// Inputs have a pointer and a length. Results have an output place for each.
template<class View, class Element> struct range_parameter {
  static constexpr size_t width = 2;
  template<size_t I> static View read(auto& args) noexcept {
    using Ptr = decltype(std::declval<View>().data());
    return {reinterpret_cast<Ptr>(operand_at<I, Element*>(args)), operand_at<I+1, size_t>(args)};
  }
  template<size_t I> static void write(auto& args, View v) noexcept {
    *operand_at<I, Element**>(args) = reinterpret_cast<Element*>(v.data());
    *operand_at<I+1, size_t*>(args) = v.size();
  }
};

template<class T> struct parameter<std::span<T>> : range_parameter<std::span<T>, T> {};
template<> struct parameter<std::string_view> : range_parameter<std::string_view, const uint8_t> {};

template<class... Fields>
constexpr auto offsets() noexcept {
  size_t end = 0;
  return std::array<size_t, sizeof...(Fields)+1>{end, (end += parameter<Fields>::width)...};
}

template<class T> struct results {
  template<size_t I> static bool publish(auto& args, T&& value) noexcept {
    static_assert(I + parameter<T>::width == std::tuple_size_v<std::remove_reference_t<decltype(args)>>);
    parameter<T>::template write<I>(args, value);
    return true;
  }
};

template<class... Fields> struct outputs {
  template<size_t I> static bool publish(auto& args, auto&& values) noexcept {
    constexpr auto starts = offsets<Fields...>();
    static_assert(I + starts.back() == std::tuple_size_v<std::remove_reference_t<decltype(args)>>);
    [&]<size_t... N>(std::index_sequence<N...>) {
      (parameter<Fields>::template write<I+starts[N]>(args, std::get<N>(values)), ...);
    }(std::index_sequence_for<Fields...>());
    return true;
  }
};

template<class... T> struct results<std::tuple<T...>> : outputs<T...> {};
template<class T, class U> struct results<std::pair<T, U>> : outputs<T, U> {};
template<class T> struct results<std::optional<T>> {
  template<size_t I> static bool publish(auto& args, std::optional<T>&& value) noexcept {
    return value && results<T>::template publish<I>(args, std::move(*value));
  }
};

template<class R, bool Nothrow, class... Params> struct method {
  static constexpr bool no_throw = Nothrow;
  template<auto Method, class H, class... Raw>
  static bool call(H& host, Raw&... raw) noexcept(Nothrow) {
    constexpr auto starts = offsets<Params...>();
    auto run = [&]<size_t... I>(std::index_sequence<I...>) -> R {
      if constexpr (std::is_same_v<void(Params...), void(Raw...)>) {
        return (host.*Method)(raw...);
      } else {
        auto args = std::tie(raw...);
        return (host.*Method)(parameter<Params>::template read<starts[I]>(args)...);
      }
    };
    using Indices = std::index_sequence_for<Params...>;
    if constexpr (std::is_void_v<R>) {
      static_assert(starts.back() == sizeof...(Raw));
      run(Indices{});
      return true;
    } else if constexpr (std::is_same_v<R, bool> && starts.back() == sizeof...(Raw)) {
      return run(Indices{});
    } else {
      auto args = std::tie(raw...);
      return results<R>::template publish<starts.back()>(args, run(Indices{}));
    }
  }
};

template<class R, class H, class... P, bool N>
auto signature(R (H::*)(P...) noexcept(N)) -> method<R, N, P...>;
template<class R, class H, class... P, bool N>
auto signature(R (H::*)(P...) const noexcept(N)) -> method<R, N, P...>;

template<auto Method> using method_type = decltype(signature(Method));

}

namespace vive::borrowed {

// The host supplies the exception boundary when Method can throw.
template<auto Method, class Host, class... Raw>
bool dispatch(Host& host, Raw... args) noexcept(detail::method_type<Method>::no_throw) {
  return detail::method_type<Method>::template call<Method>(host, args...);
}

namespace detail {

template<class Host> struct direct {
  static const Host& receiver(const void* state) noexcept { return *static_cast<const Host*>(state); }
  template<auto Method, class... Args>
  static bool call(const void* state, Args... args) noexcept {
    static_assert(method_type<Method>::no_throw, "a Vive callback must not unwind");
    return dispatch<Method>(receiver(state), args...);
  }
};

template<class Interface>
using table = std::remove_cvref_t<decltype(*std::declval<Interface>().vtable)>;

template<class Interface, class Target, auto... Methods>
inline constexpr table<Interface> callback_table{Target::template call<Methods>...};

template<class Interface> struct member_inputs;

template<auto... Methods> struct members {
  template<class Interface, class Target>
  static constexpr Interface bind(const void* state) noexcept {
    if constexpr ((std::is_member_object_pointer_v<decltype(Methods)> || ...)) {
      using Slots = typename member_inputs<Interface>::template bind<Methods...>;
      return Slots::template bind<Interface, Target>(state);
    } else {
      using Table = table<Interface>;
      static_assert(!requires { Table{Target::template call<Methods>..., nullptr}; },
                    "a Vive callback needs one method per table slot");
      return {state, &callback_table<Interface, Target, Methods...>};
    }
  }
};

template<class Interface, class Host, auto... Methods>
constexpr auto select() {
  if constexpr (sizeof...(Methods))
    return members<Methods...>{};
  else if constexpr (requires { &Host::operator(); } &&
                     !requires { table<Interface>{nullptr, nullptr}; })
    return members<&Host::operator()>{};
  else
    return typename methods<Interface>::template named<Host>{};
}

// Overload resolution uses the exact signature of each table slot. Consume
// one leading loan (optionally after Prefix), leaving any other loans explicit.
template<class Store, class... Prefix> struct loan_binding {
  template<class Next> struct target {
    using Owner = decltype(Store{}(Next::receiver(nullptr)));
    using Loan = typename std::remove_reference_t<Owner>::loan_type;
    static_assert(std::is_lvalue_reference_v<Owner> && noexcept(Store{}(Next::receiver(nullptr))),
                  "select a live reentrant store with a noexcept function");

    template<auto Method, class... Args>
    static bool enter(const void* state, Loan* loan, Args... args) noexcept {
      return Store{}(Next::receiver(state)).with_loan(loan, [&] {
        return Next::template call<Method>(state, args...);
      });
    }

    template<auto Method, class... Args> requires (sizeof...(Prefix) > 0)
    static bool enter(const void* state, Prefix..., Loan* loan, Args... args) noexcept {
      return enter<Method>(state, loan, args...);
    }

    template<auto Method, class... Args>
    static bool call(const void* state, Args... args) noexcept {
      using Entry = bool (*)(const void*, Args...) noexcept;
      if constexpr (requires { static_cast<Entry>(&enter<Method>); })
        return static_cast<Entry>(&enter<Method>)(state, args...);
      else
        return Next::template call<Method>(state, args...);
    }
  };
};

}

template<class... Prefix, class Store> requires std::is_empty_v<Store>
constexpr auto on_loan(Store) noexcept { return detail::loan_binding<Store, Prefix...>{}; }

template<class Interface, auto... Methods, class Host, class Store, class... Prefix>
  requires std::is_lvalue_reference_v<Host>
[[nodiscard]] constexpr Interface callback(Host&& host, detail::loan_binding<Store, Prefix...>) noexcept {
  using H = std::remove_cvref_t<Host>;
  using Pack = decltype(detail::select<Interface, H, Methods...>());
  using Target = typename detail::loan_binding<Store, Prefix...>::template target<detail::direct<H>>;
  return Pack::template bind<Interface, Target>(std::addressof(host));
}

#if defined(__cpp_exceptions)
// Bound interfaces share the first exception of each synchronous invocation.
template<class Host> class host_calls {
  mutable std::exception_ptr error_;

public:
  Host& host;
  explicit host_calls(Host& receiver) noexcept : host(receiver) {}
  host_calls(Host&&) = delete;
  host_calls(const host_calls&) = delete;

  class exception_scope {
    friend class host_calls;
    std::exception_ptr& active_;
    std::exception_ptr outer_{};
    explicit exception_scope(std::exception_ptr& active) noexcept : active_(active) {
      std::swap(active_, outer_);
    }

  public:
    exception_scope(const exception_scope&) = delete;
    ~exception_scope() { std::swap(active_, outer_); }
  };

  [[nodiscard]] exception_scope scope() const & noexcept { return exception_scope(error_); }
  exception_scope scope() const && = delete;

  static Host& receiver(const void* state) noexcept { return static_cast<const host_calls*>(state)->host; }

  template<auto Method, class... Args>
  static bool call(const void* state, Args... args) noexcept {
    const auto& calls = *static_cast<const host_calls*>(state);
    try {
      return dispatch<Method>(calls.host, args...);
    } catch (...) {
      if (!calls.error_) calls.error_ = std::current_exception();
      return false;
    }
  }

  template<class Interface, auto... Methods>
  [[nodiscard]] Interface bind() & noexcept {
    using Pack = decltype(detail::select<Interface, std::remove_cv_t<Host>, Methods...>());
    return Pack::template bind<Interface, host_calls>(this);
  }

  template<class Interface, auto... Methods, class Store, class... Prefix>
  [[nodiscard]] Interface bind(detail::loan_binding<Store, Prefix...>) & noexcept {
    using Pack = decltype(detail::select<Interface, std::remove_cv_t<Host>, Methods...>());
    using Target = typename detail::loan_binding<Store, Prefix...>::template target<host_calls>;
    return Pack::template bind<Interface, Target>(this);
  }

  void rethrow() const {
    if (error_) std::rethrow_exception(std::exchange(error_, nullptr));
  }
};
#endif

}

#endif
