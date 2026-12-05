// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_SHARED_H
#define VIVE_SHARED_H

#include <cstddef>
#include <utility>

namespace vive {

// Each copy pins the same address. All handles belong to one thread.
template<class T> class local_shared {
  struct node {
    T value;
    std::size_t refs = 1;
  };
  node* held_ = nullptr;

  class editor {
    local_shared& slot_;
    node* held_;
    friend class local_shared;

    explicit editor(local_shared& s) noexcept
        : slot_(s), held_(s.use_count() == 1 ? std::exchange(s.held_, nullptr) : nullptr) {}

  public:
    editor(const editor&) = delete;
    ~editor() {
      if (!held_) return;
      // Reentrant code may have published a replacement into the vacant slot.
      if (slot_.held_) delete held_;
      else slot_.held_ = held_;
    }
    explicit operator bool() const noexcept { return held_ != nullptr; }
    T& operator*() & noexcept { return held_->value; }
  };

public:
  local_shared() noexcept = default;
  explicit local_shared(T&& value) : held_(new node{std::move(value)}) {}
  local_shared(const local_shared& other) noexcept : held_(other.held_) {
    if (held_) ++held_->refs;
  }
  local_shared(local_shared&& other) noexcept : held_(std::exchange(other.held_, nullptr)) {}
  local_shared& operator=(local_shared other) noexcept {
    std::swap(held_, other.held_);
    return *this;
  }
  ~local_shared() {
    if (held_ && --held_->refs == 0) delete held_;
  }
  explicit operator bool() const noexcept { return held_ != nullptr; }
  bool operator==(const local_shared&) const noexcept = default;
  const T& operator*() const & noexcept { return held_->value; }
  const T& operator*() const && = delete;
  std::size_t use_count() const noexcept { return held_ ? held_->refs : 0; }
  [[nodiscard]] editor edit() & noexcept { return editor(*this); }

  // An exclusive edit is in place. Otherwise apply decides whether to publish.
  template<class Make, class Apply>
#if __has_cpp_attribute(gnu::always_inline)
  [[gnu::always_inline]]
#endif
  void update(Make&& make, Apply&& apply) & {
    if (auto loan = edit()) {
      const local_shared none;
      apply(*loan, std::size_t{1}, none);
      return;
    }
    // Either callback can release the last reader or replace this slot.
    const auto readers = use_count();
    const auto prior = *this;
    T fresh = make();
    if (apply(fresh, readers, prior)) *this = local_shared(std::move(fresh));
  }
};

}
#endif
