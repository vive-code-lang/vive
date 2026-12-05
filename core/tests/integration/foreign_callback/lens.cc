#define VIVE_CPP_SPANS
#include "vive_borrowed.h"
#include "lines.h"
#include <cassert>

static int released;
struct Window {
  uint64_t item;
  explicit Window(uint64_t n) : item(n) {}
  Window(const Window&) = delete;
  ~Window() { ++released; }
  std::span<const uint64_t> data() const noexcept { return {&item, 1}; }
};

bool visit_window(bool (*read)(void *, const vv_obj_Lens *, uint64_t *),
                  void *ctx, uint64_t n, uint64_t *out) {
  if (!n) return false;
  const Window window(n);
  const auto lens = vive::borrowed::callback<vv_obj_Lens, &Window::data>(window);
  return read(ctx, &lens, out);
}

int main() {
  uint64_t out;
  assert(vive_at(0, 0, &out) && out == 0 && released == 0);
  assert((vive_at)(7, 0, &out) && out == 7 && released == 1);
  assert(vive_at(7, 1, &out) && out == 0 && released == 2);
  out = 81;
  assert(!vive_at(7, 9, &out) && out == 81 && released == 3);
}
