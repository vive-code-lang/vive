// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_BORROWED_H
#define VIVE_BORROWED_H

#include "vive_core.h"
#include "vive_callbacks.h"
#include "vive_shared.h"
#include <array>
#include <bit>
#include <concepts>
#include <memory>
#include <optional>
#include <ranges>
#include <span>
#include <stdint.h>
#include <tuple>
#include <type_traits>
#include <utility>

#if __has_cpp_attribute(gnu::always_inline)
#define VV_BORROWED_INLINE [[gnu::always_inline]] static inline
#else
#define VV_BORROWED_INLINE static inline
#endif

namespace vive::borrowed::detail {

struct handle_access;
template<class T> class lender;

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

}

namespace vive {
template<auto Entry> class bound_call;
}

namespace vive::detail {
struct bound_access {
  template<class Site>
  static constexpr auto run = Site::run;
  template<class Site>
  static auto const& frame(const Site& site) noexcept { return site.frame_; }
};
}

namespace vive {
// A fresh output is independent of its source and usable after success.
template<class State> class snapshot {
  State state_{};
  friend struct borrowed::detail::handle_access;
};

// The checked worker edits value in place. Only a successful constructor
// publishes a disposer, and a fault clears it after unwinding the value.
template<class State> class value_owner {
  static void release(State* s) noexcept {
    if (auto drop = std::exchange(s->drop, nullptr)) drop(&s->value);
  }
  detail::owned_state<State, release> owner_;
  friend struct borrowed::detail::handle_access;

public:
  // Keep value-initialization from clearing the entire inactive payload.
  value_owner() noexcept {}
  explicit operator bool() const noexcept { return owner_.get()->drop != nullptr; }
  void reset() noexcept { owner_.reset(); }
};

// A projected reference borrows the original storage. Its lender must
// remain live, stationary and unchanged for the duration of the loan.
template<class State, class Read> class value_ref {
  static_assert(std::is_same_v<typename Read::state_type, State>);
  using source = borrowed::detail::lender<const value_owner<State>>;
  Read value_{};
  friend struct borrowed::detail::handle_access;

public:
  value_ref() = default;
  template<class T> requires std::is_convertible_v<T, source>
  value_ref(T&& owner) noexcept {
    const auto* s = source(std::forward<T>(owner)).address();
    value_ = {&s->value, &s->drop};
  }
};

template<class T> class opaque_buffer {
  detail::owned_state<vv_buffer_state, vv_buffer_state_dispose> owner_;
  friend struct borrowed::detail::handle_access;
  template<class> friend class buffer;

public:
  void reset() noexcept { owner_.reset(); }
  std::size_t size() const noexcept { return owner_.get()->buffer.len; }
  bool empty() const noexcept { return size() == 0; }
  std::size_t capacity() const noexcept { return owner_.get()->buffer.cap; }
};

template<class T> class buffer : public opaque_buffer<T> {
  using opaque_buffer<T>::owner_;

public:
  using opaque_buffer<T>::size;
  T* data() & noexcept { return static_cast<T*>(owner_.get()->buffer.data); }
  const T* data() const & noexcept { return static_cast<const T*>(owner_.get()->buffer.data); }
  const T* data() const && = delete;
  T* begin() & noexcept { return data(); }
  const T* begin() const & noexcept { return data(); }
  const T* begin() const && = delete;
  T* end() & noexcept { return data() + size(); }
  const T* end() const & noexcept { return data() + size(); }
  const T* end() const && = delete;
  std::span<T> span() & noexcept { return {data(), size()}; }
  std::span<const T> span() const & noexcept { return {data(), size()}; }
  std::span<const T> span() const && = delete;
  T& operator[](std::size_t i) & noexcept { return span()[i]; }
  const T& operator[](std::size_t i) const & noexcept { return span()[i]; }
  const T& operator[](std::size_t) const && = delete;
};
}

namespace vive::borrowed {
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

namespace detail {
// A result borrows the original storage. Keep its lender live and stationary
// and end every incompatible access while using it. Length counts elements.
template<class T, class Descriptor> class result_range {
  Descriptor value_{};
  friend struct handle_access;
  template<class, class> friend struct range_parameter;
  result_range(T* p, std::size_t n) noexcept : value_{reinterpret_cast<decltype(value_.data)>(p), n} {}

public:
  result_range() = default;
  T* data() const noexcept { return reinterpret_cast<T*>(value_.data); }
  T* begin() const noexcept { return data(); }
  T* end() const noexcept { return begin() + size(); }
  std::size_t size() const noexcept { return value_.len; }
  bool empty() const noexcept { return size() == 0; }
  explicit operator bool() const noexcept { return !empty(); }
  std::span<T> span() const noexcept { return {data(), size()}; }
  T& operator[](std::size_t i) const noexcept { return span()[i]; }
  T& front() const noexcept { return span().front(); }
  T& back() const noexcept { return span().back(); }
};
}

template<class T> class slice : public detail::result_range<const T, vv_slice> {
  using detail::result_range<const T, vv_slice>::result_range;
};
template<class T> using view = detail::result_range<const T, vv_bytes>;
template<class T> using mutview = detail::result_range<T, vv_mutbytes>;

namespace detail {

template<class T> struct parameter<slice<T>> : range_parameter<slice<T>, const T> {};
template<class T, class D> struct parameter<result_range<T,D>> : range_parameter<result_range<T,D>, T> {};

// Keep the real descriptor address for overlap checks and bound calls.
struct handle_access {
  template<class T> static auto address(value_owner<T>& x) noexcept { return x.owner_.get(); }
  template<class T> static auto address(const value_owner<T>& x) noexcept { return x.owner_.get(); }
  template<class S, class R> static auto address(value_ref<S,R>& x) noexcept { return &x.value_; }
  template<class S, class R> static auto address(const value_ref<S,R>& x) noexcept { return &x.value_; }
  template<class S, class R> static R read(value_ref<S,R> x) noexcept { return x.value_; }
  template<class S, class R> static value_ref<S,R> borrow(R reader) noexcept {
    value_ref<S,R> ref;
    ref.value_ = reader;
    return ref;
  }
  template<class T> static auto address(snapshot<T>& x) noexcept { return &x.state_; }
  template<class T> static auto address(const snapshot<T>& x) noexcept { return &x.state_; }
  template<class T, class D> static auto address(result_range<T,D>& x) noexcept { return &x.value_; }
  template<class T> static auto address(opaque_buffer<T>& x) noexcept { return x.owner_.get(); }
  template<class T> static auto address(const opaque_buffer<T>& x) noexcept { return x.owner_.get(); }
};

// An input and both host return forms carry the same reader.
template<class S, class R> struct parameter<value_ref<S,R>> {
  static constexpr size_t width = 1;
  template<size_t I> static value_ref<S,R> read(auto& args) noexcept {
    return handle_access::borrow<S>(std::get<I>(args));
  }
  template<size_t I> static void write(auto& args, value_ref<S,R> ref) noexcept {
    *operand_at<I, R*>(args) = handle_access::read(ref);
  }
};

template<class State> struct parameter<const value_owner<State>&> {
  static constexpr size_t width = 1;
  template<size_t I> static void write(auto& args, const value_owner<State>& owner) noexcept {
    using Read = std::remove_reference_t<decltype(*std::get<I>(args))>;
    parameter<value_ref<State,Read>>::template write<I>(args, owner);
  }
};

// Move the package disposer with the live value in either direction.
template<class Owner, auto Value> struct owner_parameter {
  static constexpr size_t width = 1;
  static auto address(Owner& out) noexcept {
    if constexpr (std::is_same_v<Owner, slot_state>) return out.get();
    else return handle_access::address(out);
  }
  template<size_t I> static Owner read(auto& args) noexcept {
    auto transfer = std::get<I>(args);
    static_assert(std::is_same_v<Owner, typename decltype(transfer)::owner_type>,
                  "host method and Vive owner types differ");
    Owner out;
    auto* state = address(out);
    using State = std::remove_pointer_t<decltype(state)>;
    if constexpr (std::is_same_v<Owner, value_owner<State>>)
      state->*Value = *transfer.store;
    else
      state->*Value = std::exchange(*transfer.store, {});
    state->drop = transfer.drop;
    return out;
  }
  template<size_t I> static void write(auto& args, Owner& value) noexcept {
    auto* from = address(value);
    if constexpr (std::is_same_v<decltype(from), vv_buffer_state*>) {
      auto* out = std::get<I>(args);
      using Result = std::remove_pointer_t<decltype(out)>;
      static_assert(std::is_same_v<Owner, typename Result::owner_type>,
                    "host method and Vive owner types differ");
      vive::detail::move_state(out->state, *from);
    } else {
      vive::detail::move_state(*operand_at<I, decltype(from)>(args), *from);
    }
  }
};

template<class T> struct parameter<buffer<T>> : owner_parameter<buffer<T>, &vv_buffer_state::buffer> {};
template<class T> struct parameter<opaque_buffer<T>> : owner_parameter<opaque_buffer<T>, &vv_buffer_state::buffer> {};
template<> struct parameter<slot_state> : owner_parameter<slot_state, &vv_slot_state::slots> {};
template<class State> struct parameter<value_owner<State>> : owner_parameter<value_owner<State>, &State::value> {};

template<class H> concept wrapped =
    std::is_lvalue_reference_v<H> && requires(H h) { handle_access::address(h); };

template<class U, class T> concept handle =
    std::is_lvalue_reference_v<U> && std::is_convertible_v<std::remove_reference_t<U>*, T*>;

// Constrain the conversion, leaving each exported function one address.
template<class T> class lender {
  using pointer = decltype(handle_access::address(std::declval<T&>()));
  pointer state_;
  explicit lender(pointer state) noexcept : state_(state) {}
public:
  template<handle<T> U> lender(U&& v) noexcept : state_(handle_access::address(v)) {}
  template<class U> requires std::is_convertible_v<U*, T*>
  lender(lender<U> loan) noexcept : state_(loan.address()) {}
  pointer address() const noexcept { return state_; }

  template<class Loan, class F> requires std::is_same_v<decltype(Loan::bound), pointer>
  bool visit(Loan *loan, F&& f) const {
    auto *bound = loan_ops<Loan>::bind(loan, state_);
    return bound && f(lender(bound));
  }
  template<class Loan, class F>
  static bool forward(Loan *loan, F&& f) {
    struct scope {
      Loan *loan;
      std::remove_pointer_t<pointer> temp;
      ~scope() { loan_ops<Loan>::close(loan, &temp); }
    } current;
    current.loan = loan;
    auto *bound = loan_ops<Loan>::open(loan, &current.temp);
    return bound && f(lender(bound));
  }
  template<class F> bool visit(vv_buffer_loan *loan, F&& f) const {
    auto *bound = vv_buffer_loan_bind(loan, state_);
    return bound && f(lender(bound));
  }
};

template<class T> struct watched { T value; };

template<class T> T&& argument(T&& arg) noexcept { return std::forward<T>(arg); }
template<class T> T argument(watched<T> arg) noexcept { return arg.value; }

template<class U> using operand = decltype(detail::argument(std::declval<U>()));
template<class U, class T> concept readable = std::is_convertible_v<operand<U>, T>;
template<class U, class T> concept bindable =
    std::is_convertible_v<operand<U&>, T> &&
    (std::is_pointer_v<T> || std::ranges::borrowed_range<operand<U>> ||
     (std::is_lvalue_reference_v<T> && handle<operand<U>, std::remove_reference_t<T>>));

// Converting a temporary container to span<const T> would hide its lifetime.
template<class View> struct retained : View {
  retained() = default;
  template<bindable<View> T>
  retained(T&& range) : View(detail::argument(std::forward<T>(range))) {}
  template<class T> requires std::is_constructible_v<View, T*, size_t>
  retained(T* ptr, size_t count) : View(ptr, count) {}
};

template<class T, class Saved> bool changed(const T&, const Saved&) noexcept { return false; }

template<class T, class Saved> bool changed(watched<T> arg, const Saved& saved) noexcept {
  if constexpr (std::is_pointer_v<T>)
    return arg.value != saved;
  else if constexpr (std::is_pointer_v<Saved>)
    return handle_access::address(arg.value) != saved;
  else if constexpr (std::ranges::range<T>)
    return arg.value.size() != saved.len || static_cast<const void*>(arg.value.data()) != saved.data;
  else {
    using ref = value_ref<typename Saved::state_type, Saved>;
    auto current = handle_access::read(ref(arg.value));
    return current.value != saved.value || current.domain != saved.domain;
  }
}

template<class Interface, class... Args>
auto first_interface(bool (*)(const Interface*, Args...)) -> Interface;

template<class... Params>
auto last_parameter(bool (*)(Params...)) -> decltype((std::type_identity<Params>{}, ...));

template<class T> auto reference_result(std::type_identity<const T**>) -> const T*;
template<class T> auto reference_result(std::type_identity<lender<slice<T>>>) -> slice<T>;
template<class T, class D>
auto reference_result(std::type_identity<lender<result_range<T,D>>>) -> result_range<T,D>;
template<class S, class R>
auto reference_result(std::type_identity<lender<value_ref<S,R>>>) -> value_ref<S,R>;

template<bool Typed = false, class T> decltype(auto) result_address(T& x) noexcept {
  if constexpr (Typed && wrapped<T&>) return (x);
  else if constexpr (wrapped<T&>) return handle_access::address(x);
  else return std::addressof(x);
}

template<class T>
using abi_value = std::conditional_t<std::same_as<T, float>, uint32_t,
                  std::conditional_t<std::same_as<T, double>, uint64_t, T>>;

// Each export specifies its fresh result types. Instantiate tuple construction
// only when a caller collects the results of that export.
template<class T, class... More> struct fresh_values {
  // Default-initialize all fresh places. Constructing a tuple
  // before the call would zero scalars that the worker overwrites on success.
  template<class U> struct output {
    abi_value<U> value;
    output() {}
    decltype(auto) get() {
      if constexpr (std::same_as<U, abi_value<U>>) return (value);
      else return std::bit_cast<U>(value);
    }
  };

  template<bool Typed = false, class Read, class... Args>
  VV_BORROWED_INLINE auto collect(Read read, Args&&... args) {
    auto receive = [&](output<T>&& first, output<More>&&... rest) {
      bool ok = read(std::forward<Args>(args)..., result_address<Typed>(first.value), result_address<Typed>(rest.value)...);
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
    requires requires (Args&&... args, abi_value<T>&... outputs) {
      call{}(std::forward<Args>(args)..., result_address<true>(outputs)...);
    }
  VV_BORROWED_INLINE auto get(Args&&... args) {
    return result_values<FP, T...>::template collect<true>(call{}, std::forward<Args>(args)...);
  }
};

template<auto Read> struct projection : linked_reader<Read, typename linked<Read>::results> {};

// A generated logical range T(&)[] occupies two C arguments. Only a
// reborrow of the same element, including constness, can omit its count.
template<class M, class W> inline constexpr bool singleton = false;
template<class T> inline constexpr bool singleton<T(&)[], T*> = true;

template<class Method, class Worker> struct binding;
template<class... M, class... W>
  requires (sizeof...(M) == sizeof...(W)) && ((std::is_same_v<M, W> || singleton<M, W>) && ...)
struct binding<void(M...), void(W...)> {
  static constexpr size_t projections = (size_t(0) + ... + singleton<M, W>);

  template<class Site, class... Raw>
  static bool run(const void* frame, Raw... raw) noexcept {
    constexpr auto indices = [] {
      struct {
        std::array<size_t, sizeof...(Raw) - projections> pass;
        std::array<size_t, projections> check;
      } indices{};
      size_t next = 0, pass = 0, check = 0;
      auto input = [&](bool range, bool project) {
        indices.pass[pass++] = next++;
        if (range) indices.pass[pass++] = next++;
        if (project) indices.check[check++] = next++;
      };
      (input(std::is_unbounded_array_v<std::remove_reference_t<W>>, singleton<M, W>), ...);
      return indices;
    }();
    auto args = std::tie(raw...);
    return [&]<size_t... I, size_t... J>(std::index_sequence<I...>, std::index_sequence<J...>) {
      return ((std::get<indices.check[J]>(args) == 1) && ...) &&
             ::vive::detail::bound_access::run<Site>(frame, std::get<indices.pass[I]>(args)...);
    }(std::make_index_sequence<indices.pass.size()>{}, std::make_index_sequence<projections>{});
  }
};

template<class Interface, class Site>
using bound_inputs = binding<typename Interface::vv_inputs, typename Site::vv_inputs>;

// A field selects a frame within the borrowed host. Check the logical
// method before flattening it, just as when borrowing a single worker.
template<auto Field, class Inputs> struct bound_member {
  static constexpr bool no_throw = true;
  template<auto, class Host, class... Raw>
  static bool call(Host& host, Raw... args) noexcept {
    const auto& site = host.*Field;
    using Site = std::remove_cvref_t<decltype(site)>;
    using Match = binding<Inputs, typename Site::vv_inputs>;
    static_assert(requires { Match::projections; }, "bound worker and Vive method inputs differ");
    auto* frame = &::vive::detail::bound_access::frame(site);
    if constexpr (Match::projections) return Match::template run<Site>(frame, args...);
    else return ::vive::detail::bound_access::run<Site>(frame, args...);
  }
};

template<auto Field, class Inputs>
auto signature(bound_member<Field, Inputs>) -> bound_member<Field, Inputs>;

template<auto Member, class Inputs>
constexpr auto method_slot() {
  if constexpr (std::is_member_object_pointer_v<decltype(Member)>)
    return bound_member<Member, Inputs>{};
  else return Member;
}

template<class... Inputs> struct signatures {
  template<auto... Methods>
  using bind = members<method_slot<Methods, Inputs>()...>;
};

template<class Interface> struct member_inputs : signatures<typename Interface::vv_inputs> {};

template<class Interface, class Host> inline constexpr bool can_receive = true;
template<class Interface, auto Entry>
inline constexpr bool can_receive<Interface, ::vive::bound_call<Entry>> =
    requires { bound_inputs<Interface, ::vive::bound_call<Entry>>::projections; };

template<class Interface, class Site>
inline constexpr auto bound_table = [] {
  using Inputs = bound_inputs<Interface, Site>;
  if constexpr (Inputs::projections)
    return table<Interface>{Inputs::template run<Site>};
  else
    return table<Interface>{::vive::detail::bound_access::run<Site>};
}();

template<class Interface, auto... Methods, class Host>
constexpr Interface receiver(const Host& host) noexcept {
  using Pack = decltype(select<Interface, Host, Methods...>());
  return Pack::template bind<Interface, direct<Host>>(std::addressof(host));
}

template<class Interface, auto Entry>
constexpr Interface receiver(const ::vive::bound_call<Entry>& site) noexcept {
  return {std::addressof(::vive::detail::bound_access::frame(site)),
          &bound_table<Interface, ::vive::bound_call<Entry>>};
}
}

// Reenter with the original element type and the pointer from the current loan.
template<class T, class F>
  requires std::is_same_v<decltype(detail::handle_access::address(std::declval<T&>())), vv_buffer_state*>
[[nodiscard]] bool with_loan(T& buffer, vv_buffer_loan *loan, F&& visit) {
  return detail::lender<T>(buffer).visit(loan, std::forward<F>(visit));
}

namespace detail {
template<class Loan> concept record_loan = requires { loan_ops<Loan>::open; };
template<record_loan Loan>
using record_lender = lender<value_owner<std::remove_pointer_t<decltype(Loan::bound)>>>;
}

template<detail::record_loan Loan, class F>
[[nodiscard]] bool with_loan(detail::record_lender<Loan> owner, Loan *loan, F&& visit) {
  return owner.visit(loan, std::forward<F>(visit));
}

template<detail::record_loan Loan, class F>
[[nodiscard]] bool with_loan(Loan *loan, F&& visit) {
  return detail::record_lender<Loan>::forward(loan, std::forward<F>(visit));
}

// Borrow a named receiver. Instances share one table in declaration order.
template<class Interface, auto... Methods, class Host>
  requires std::is_lvalue_reference_v<Host> &&
           (sizeof...(Methods) != 0 || detail::can_receive<Interface, std::remove_cvref_t<Host>>)
[[nodiscard]] constexpr Interface callback(Host&& host) noexcept {
  return detail::receiver<Interface, Methods...>(host);
}

#if defined(__cpp_exceptions)
// Give Vive a chance to handle the refusal and finish all cleanup first.
template<auto Request, class Interface = decltype(detail::first_interface(Request)),
         auto... Methods, class Host, class... Args>
[[nodiscard]] static bool invoke(Host& host, Args&&... args) {
  host_calls calls{host};
  const auto port = calls.template bind<Interface, Methods...>();
  if (::vive::entry<Request>(&port, std::forward<Args>(args)...)) return true;
  calls.rethrow();
  return false;
}
#endif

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

// Only public records with direct floating fields have a native value type.
template<class T> struct native;

namespace detail {
template<class T> struct record_projection;

// Read just this member's representation. A positional C record can have
// either of its two union aliases active. Neither has to be read as a value.
template<class To, class From, class Record>
To record_field(const Record& src, size_t offset) noexcept {
  From value;
  auto bytes = std::as_bytes(std::span(std::addressof(src), 1));
  (memcpy)(std::addressof(value), bytes.data() + offset, sizeof value);
  if constexpr (std::same_as<To, From>) return value;
  else return std::bit_cast<To>(value);
}
} // namespace detail

#define VV_RECORD_FIELD(field) \
  .field = record_field<decltype(To::field), decltype(From::field)>(src, offsetof(From, field))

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
    if (I < std::size(P::floats)) return P::floats[I];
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

// A temporary reader can lend both addresses by value.
template<class State, class Read>
auto watch(const value_ref<State,Read>&& input) noexcept {
  return detail::watched{input};
}

// A buffer can bind as an owner or as a range. Keep its identity until
// the saved parameter determines which address and extent to compare.
template<class T> requires (std::is_pointer_v<std::remove_cvref_t<T>> ||
                            detail::wrapped<T> || std::ranges::borrowed_range<T>)
auto watch(T&& input) {
  if constexpr (std::is_pointer_v<std::remove_cvref_t<T>>)
    return detail::watched{input};
  else if constexpr (detail::wrapped<T>)
    return detail::watched<T>{input};
  else
    return detail::watched{std::span{std::forward<T>(input)}};
}
}

template<class T>
inline constexpr bool std::ranges::enable_view<vive::borrowed::slice<T>> = true;
template<class T, class D>
inline constexpr bool std::ranges::enable_view<vive::borrowed::detail::result_range<T,D>> = true;
template<class T, class D>
inline constexpr bool std::ranges::enable_borrowed_range<vive::borrowed::detail::result_range<T,D>> = true;
#endif
