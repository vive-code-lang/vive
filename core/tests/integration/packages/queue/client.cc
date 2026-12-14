#define VIVE_CPP_NAMES
#define VIVE_CPP_SPANS
#include "queue.h"
#include <array>
#include <bit>
#include <cassert>
#include <initializer_list>
#include <memory>
#include <utility>
#include <string_view>
#include <type_traits>

template<class R>
concept ByteRange = requires(R&& range) { vive::borrowed::bytes(std::forward<R>(range)); };
static_assert(!ByteRange<std::array<uint32_t, 1>>);
static_assert(!ByteRange<std::array<std::unique_ptr<int>, 1>&>);

template<class... Args>
concept StampedRow = requires(Args&&... args) {
    vive::borrowed::get_if<vive::borrowed::vive_stamped_row>(
        vive::borrowed::values, std::forward<Args>(args)...);
};

bool length_elsewhere(vv_slot_state *queue, uint64_t *value);

static void check_label(decltype(&vive_queue_label) read) {
    vive::slot_state queue, notes;
    static const uint8_t bytes[] = {'A', 0, 'B'};
    struct Source {
        const vv_slot_state *store;
        const vv_slot_state& lookup() const noexcept { return *store; }
        std::span<const uint8_t> label() const noexcept { return bytes; }
    } state{queue.get()};
    auto source = vive::borrowed::callback<vive::types::Source>(state);
    vv_slice label{};
    uint64_t value;
    assert(vive_queue(queue.get(), 1, 42, &value));
    assert(read(&source, &label) && label.data == bytes && label.len == sizeof bytes);
    struct Relay {
        const vv_obj_Source* source;
        const vv_slot_state& store;
        const vv_slot_state& lookup() const noexcept { return store; }
        auto label() const noexcept {
            return vive::borrowed::get_if<vive::borrowed::vive_queue_label>(source);
        }
    } relay{&source, *queue.get()};
    auto port = vive::borrowed::callback<vv_obj_Source>(relay);
    assert(read(&port, &label) && label.data == bytes);
    // Both stores are occupied. Only the original resident type can be lent.
    vive::slot_state peer;
    assert(vive_append_pair(0, queue.get(), 7, notes.get(), peer.get(), &value));
    state.store = notes.get();
    assert(!read(&port, &label) && label.data == bytes);
}

static void check_visit(decltype(&vive_visit_queue) visit) {
    namespace v = vive::borrowed;
    vive::reentrant_slot_state queue;
    vive::slot_state peer;
    static const vv_obj_Request requests[] = {{0}, {1}, {2}};
    assert(vive_request_order(requests, 1));
    assert(vive_request_order(requests, 3));
    assert(!vive_request_order(requests + 1, 2));
    struct Receiver {
        vive::reentrant_slot_state& queue;
        vive::slot_state& peer;
        bool visit(vv_slot_loan *b, std::span<const vv_obj_Request> rows) {
            assert(rows.size() == 1);
            auto mode = rows[0].field_mode;
            assert(rows.data() == &requests[mode]);
            auto *p = vv_slot_loan_bind(b, peer.get());
            assert(p == peer.get());
            uint64_t value;
            if (mode == 2) {
                assert(!vive_length_if(queue.get(), 2, &value));
                return true; // A provider cannot turn a nested fault into success.
            }
            assert(vive_queue(queue.get(), 1, mode, &value));
            assert(vive_queue(p, 1, mode, &value));
            if (mode == 1) throw mode;
            return true;
        }
    } host{queue, peer};
    v::host_calls calls{host};
    auto storage = v::on_loan<uint64_t>([](auto& h) noexcept -> auto& { return h.queue; });
    const auto visitor = calls.bind<vv_obj_Visits>(storage);
    uint64_t out = 99;
    assert(!visit(&visitor, peer.get(), queue.get(), &requests[0], 1, &out));
    assert(visit(&visitor, queue.get(), peer.get(), &requests[0], 1, &out) && out == 1);
    assert(!visit(&visitor, queue.get(), peer.get(), &requests[1], 1, &out) && out == 1);
    try { calls.rethrow(); assert(false); }
    catch (uint64_t mode) { assert(mode == 1); }
    assert(length_elsewhere(queue.get(), &out) && out == 2);
    assert(!visit(&visitor, queue.get(), peer.get(), &requests[2], 1, &out) && out == 2);
    for (auto *s : {queue.get(), peer.get()}) assert(s->failed && !s->drop);
}

static void check_paint(decltype(&vive_paint_rows) paint) {
    namespace v = vive::borrowed;
    vive::reentrant_buffer_state rows, other;
    vv_obj_Brush brush;
    struct Painter {
        vive::reentrant_buffer_state& rows;
        vv_obj_Brush& brush;
        decltype(&vive_paint_rows) run;
        bool paint(uint64_t count) const noexcept {
            uint64_t added;
            if (count == 2) {
                assert(run(&brush, rows.get(), 1, &added) && added == 1);
            } else if (count == 4) {
                assert(!run(&brush, rows.get(), 0, &added));
                return true; // Reentry fault overrides the host's success.
            }
            return vive_grow_image(rows.get(), count) && count != 3;
        }
    } host{rows, brush, paint};
    brush = v::callback<vv_obj_Brush>(host, v::on_loan([](auto& h) noexcept -> auto& { return h.rows; }));
    uint64_t added = 0;
    assert(!paint(&brush, other.get(), 1, &added));
    assert(paint(&brush, rows.get(), 2, &added) && added == 2);
    assert(!paint(&brush, rows.get(), 3, &added) && rows.get()->buffer.len == 3);
    assert(!paint(&brush, rows.get(), 4, &added) && rows.get()->failed);
    rows.reset();
    assert(paint(&brush, rows.get(), 1, &added) && added == 1);
}

static void check_typed_paint() {
    namespace v = vive::borrowed;
    vive::buffer<uint32_t> rows;
    struct Painter {
        vive::buffer<uint32_t>& rows;
        bool paint(vv_buffer_loan *loan, uint64_t count) {
            return v::with_loan(rows, loan, [&](auto dest) {
                if (!v::vive_grow_image(dest, count)) return false;
                if (count % 2 == 0) throw count;
                v::slice<uint32_t> tail;
                return v::vive_read_pixels(dest, count - 1, 1, tail) && tail[0] == 0;
            });
        }
    } host{rows};
    uint64_t added;
    auto paint = [&](uint64_t n, uint64_t retry) {
        return v::invoke<v::vive_retry_paint>(host, rows, n, retry, &added);
    };
    assert(paint(19, 0) && added == 19 && rows.span().back() == 0);
    try { (void)paint(20, 22); assert(false); }
    catch (uint64_t count) { assert(count == 20 && rows.size() == 22 && added == 19); }
    assert(paint(24, 25) && rows.size() == 25 && added == 1);
}

template <class Call>
static void check_pair(Call &pair) {
    vive::slot_state left, right, notes;
    uint64_t out = 99;
    auto append = [&](uint64_t mode, uint64_t value) {
        return pair(mode, left.get(), value, notes.get(), right.get(), &out);
    };
    assert(!pair(0, left.get(), 10, notes.get(), left.get(), &out));
    assert(!left.get()->drop && !notes.get()->drop && out == 99);

    assert(append(0, 10) && out == 21);
    assert(vive_take_note(notes.get(), &out) && out == 10);
    assert(!append(1, 20) && out == 10);
    assert(vive_take_note(notes.get(), &out) && out == 20);
    for (unsigned value : {10, 20}) {
        assert(vive_pop(left.get(), &out) && out == value);
        assert(vive_pop(right.get(), &out) && out == value + 1);
    }

    assert(!append(2, 30) && out == 21);
    for (auto *s : {&left, &right, &notes}) {
        assert(s->get()->failed && !s->get()->drop);
        s->reset();
    }
    // Rebind a previously valid address to the wrong resident type.
    assert(!vive_take_note(right.get(), &out));
    assert(!append(0, 40) && !left.get()->drop && !notes.get()->drop && out == 21);
    right.reset();
    assert(append(0, 40) && out == 81);
}

template <class Call>
static void check_bytes(Call &copy) {
    uint8_t bytes[9] = {10, 11, 12, 13, 14, 15, 16, 17};
    vv_obj_Key key{};
    uint64_t out = 99;
    auto read = [&](size_t n) {
        return copy(bytes + 8, 1, bytes, n, &key, &out);
    };
    assert(read(8) && out == 10 && bytes[8] == 10);
    key.field_index = 6;
    assert(!read(8) && out == 10 && bytes[8] == 10);
    key.field_index = 2;
    assert(!read(9) && out == 10 && bytes[8] == 10);
    assert(copy(bytes, 0, bytes, 8, &key, &out) && out == 2);
    assert(!copy(bytes, 1, bytes, 8, &key, &out) && bytes[0] == 10 && out == 2);
    assert(read(8) && out == 12 && bytes[8] == 12);
    assert(!copy(reinterpret_cast<uint8_t *>(&out), 1, bytes, 8, &key, &out) && out == 12);
    key.field_index = 4;
    assert(!read(8) && out == 12 && bytes[8] == 14);
    key.field_index = 1;
    assert(read(8) && out == 11 && bytes[8] == 11);
}

static void check_actions() {
    namespace v = vive::borrowed;
    uint8_t src[] = {17}, dst[1]{};
    vv_obj_Key key{};
    uint64_t out;
    vive::bound_call<&vive_copy_byte> copy;
    const auto increment = [&]() noexcept { ++dst[0]; return true; };
    const vv_obj_Action jobs[] = {v::callback<vv_obj_Action>(copy), v::callback<vv_obj_Action>(increment)};
    assert(!v::vive_run_actions(jobs) && dst[0] == 0);
    assert(v::bind(copy, dst, src, &key, &out));
    struct Group {
        using Reply = vive::returns<vv_obj_Group>;
        std::span<const vv_obj_Action> jobs;
        const vv_obj_Group *next;
        Reply::call_actions actions() const noexcept { return jobs; }
        std::optional<Reply::call_child> child(uint64_t id) const noexcept {
            if (id || !next) return {};
            return next;
        }
        constexpr auto borrow() const & {
            return v::callback<vv_obj_Group, &Group::child, &Group::actions>(*this);
        }
    };
    static constexpr Group empty{{}, nullptr};
    static constexpr auto end = empty.borrow();
    const Group below{jobs, &end};
    const auto leaf = below.borrow();
    const Group above{{}, &leaf};
    const auto root = above.borrow();
    assert(!vive_run_group(&root, 1) && dst[0] == 0);
    assert(vive_run_group(&root, 0) && dst[0] == 18 && out == 17);
    assert(!vive_run_group(&end, 0));
}

template<class Interface, auto Entry>
concept Receives = requires(vive::bound_call<Entry>& site) {
    vive::borrowed::callback<Interface>(site);
};

static void check_reborrow() {
    namespace v = vive::borrowed;
    vv_obj_Key key{1};
    vv_obj_Request dst{}, other{}, src[] = {{10}, {20}};
    assert(v::vive_put(&dst, 0, src, &key) && dst.field_mode == 11);
    vive::call_site<&vive_put> site;
    assert(v::call(site, &dst, 1, src, &key) && dst.field_mode == 21);
    assert(!v::call(site, &src[0], 1, src, &key) && src[0].field_mode == 10);
    vive::bound_call<&vive_put> put;
    const auto sink = v::callback<vv_obj_Sink>(put);
    assert(sink.vtable->call_put == &vive::detail::vv_run_vive_put);
    assert(v::bind(put, &dst, src, &key));
    assert(v::vive_forward(&sink, &dst, 1, src) && dst.field_mode == 21);
    assert(!v::vive_forward(&sink, &other, 0, src) && other.field_mode == 0);
    assert(!put(&dst, 0, src, 1) && dst.field_mode == 21);
    key.field_index = 6;
    assert(!v::call(put, &dst, 0, src) && dst.field_mode == 21);
    key.field_index = 2;
    assert(v::call_bound(put, &other, 0, src, &key) && other.field_mode == 12);
    assert(!v::call_bound(put, &src[0], 0, src, &key));
    assert(!v::vive_forward(&sink, &other, 1, src) && other.field_mode == 12);

    // put's word offset occupies the same ABI position as a range length.
    static_assert(!Receives<vv_obj_CopyRows, &vive_put>);
    static_assert(!Receives<vv_obj_Sink, &vive_copy_row>);
    vive::bound_call<&vive_copy_row> copy;
    const auto rows = v::callback<vv_obj_CopyRows>(copy);
    vv_obj_Request targets[3]{};
    assert(v::bind(copy, &targets[1], &src[1]));
    assert(!v::vive_forward_rows(&rows, targets, src, 0));
    assert(!rows.vtable->call_copy_row(rows.state, &targets[1], 2, &src[1], 1));
    assert(!rows.vtable->call_copy_row(rows.state, &targets[1], 1, &src[1], 0));
    assert(targets[0].field_mode == 0 && targets[1].field_mode == 0);
    assert(v::vive_forward_rows(&rows, targets, src, 1) && targets[1].field_mode == 20);

    struct Editor {
        uint64_t choose() const noexcept { return 1; }
        vive::bound_call<&vive_put> put;
        vive::bound_call<&vive_copy_row> copy_row;
    } edit;
    assert(v::bind(edit.put, &dst, src, &key));
    assert(v::bind(edit.copy_row, &targets[1], &src[1]));
    const auto port = v::callback<vv_obj_Editor>(edit);
    src[1].field_mode = 30;
    assert(v::vive_update_with(&port, &dst, targets, src));
    assert(dst.field_mode == 32 && targets[1].field_mode == 30);
    edit.copy_row.reset();
    src[1].field_mode = 40;
    assert(!v::vive_update_with(&port, &dst, targets, src));
    assert(dst.field_mode == 42 && targets[1].field_mode == 30);
}

static void check_dispatch() {
    struct Reader {
        std::string_view stored{"x\0y", 3};
        std::optional<std::pair<std::string_view, uint32_t>> find(std::string_view key) {
            if (key != stored) return {};
            return std::pair{stored.substr(2), 1u};
        }
    } reader;
    const uint8_t input[] = {'x', 0, 'y'};
    const uint8_t *suffix = nullptr;
    size_t count = 0;
    uint32_t index = 77;
    auto read = [&](size_t n) {
        return vive::borrowed::dispatch<&Reader::find>(reader, input, n, &suffix, &count, &index);
    };
    assert(!read(1) && !suffix && !count && index == 77);
    assert(read(3) && suffix == reinterpret_cast<const uint8_t*>(reader.stored.data()+2));
    assert(count == 1 && index == 1);
}

template<class T>
concept binds_bytes = requires(vive::bound_call<&vive_copy_byte>& copy, std::span<uint8_t> dst, T&& src) {
    vive::borrowed::bind(copy, dst, std::forward<T>(src), nullptr, nullptr);
};
static_assert(binds_bytes<std::array<uint8_t, 4>&> && !binds_bytes<std::array<uint8_t, 4>>);

static void check_bound_calls() {
    vive::slot_state left, right, notes;
    vive::bound_call<&vive_append_pair> append;
    uint64_t out = 0;
    assert(append.bind(left.get(), notes.get(), right.get(), &out));
    assert(append(0, 10) && out == 21);
    uint64_t note;
    assert(vive_take_note(notes.get(), &note) && note == 10);
    right.reset();
    assert(!vive_take_note(right.get(), &out));
    assert(!append(0, 7) && out == 21);
    right.reset();
    assert(append(0, 7) && out == 15);

    uint8_t dst[1], src[8] = {7, 8};
    vv_obj_Key key{};
    vive::bound_call<&vive_copy_byte> copy;
    assert(vive::borrowed::bind(copy, dst, src, &key, &out));
    assert(copy() && dst[0] == 7);
    auto relocated = copy;
    assert(!relocated());
    key.field_index = 6;
    assert(!copy() && out == 7 && dst[0] == 7);
    key.field_index = 1;
    src[1] = 9;
    assert(copy() && dst[0] == 9);
    assert(!copy.bind(src, 1, src, 2, &key, &out));
    assert(!copy() && out == 9);
    assert(copy.bind(dst, 1, src, 1, &key, &out) && !copy());
    key.field_index = 0;
    assert(copy() && out == 7);
    copy.reset();
    assert(!copy());

    namespace v = vive::borrowed;
    auto read = [&](std::span<const uint8_t> source, uint64_t *to) {
        return v::call_bound(copy, dst, v::watch(source), &key, v::watch(to));
    };
    key.field_index = 1;
    assert(read(src, &out) && out == 9);
    assert(!read({src, 1}, &out) && out == 9);
    assert(!read(dst, &out) && !copy());
    assert(!read(src, reinterpret_cast<uint64_t *>(&key)) && !copy());
    uint64_t other = 0;
    assert(read(src, &other) && other == 9);
    key.field_index = 0;
    assert(read(src, &out) && out == 7 && other == 9);
    uint8_t pair[] = {11, 12};
    assert(copy.bind(pair, 1, pair + 1, 1, &key, &out));
    assert(!copy.bind(pair, 2, pair + 1, 1, &key, &out) && !copy());
    assert(copy.bind(pair + 1, 1, pair, 1, &key, &out) && copy() && pair[1] == 11);
    assert(vive_take_note(notes.get(), &note));
    assert(v::call_bound(append, 0, left.get(), 3, notes.get(), right.get(), &out));
    assert(out == 7 && vive_take_note(notes.get(), &note) && note == 3);
}

template<class T> concept indexes_temporary = requires(T buf) { std::move(buf)[0]; };

static void check_image() {
    namespace v = vive::borrowed;
    vive::buffer<uint32_t> pixels;
    static_assert(!indexes_temporary<decltype(pixels)>);
    constexpr auto grow = vive::entry<v::vive_grow_image>;
    static_assert(!std::is_invocable_v<decltype(grow), decltype(pixels)&&, uint64_t>);
    assert(grow(pixels, 3));
    pixels[1] = 27;
    auto image = std::move(pixels);
    assert(pixels.empty() && !image.empty());
    auto capacity = image.capacity();
    assert(!v::vive_grow_image(image, UINT64_MAX));
    assert(image.size() == 3 && image.capacity() == capacity);
    assert(v::vive_grow_image(pixels, 1));
    pixels[0] = 19;
    auto first = image.data();
    {
        vive::bound_call<&vive_read_pixels> read;
        v::slice<uint32_t> row;
        constexpr auto peek = vive::entry<v::vive_read_pixels>;
        static_assert(!std::is_invocable_v<decltype(peek), decltype(image)&&, uint64_t, uint64_t, decltype(row)&>);
        assert(peek(std::as_const(image), 1, 1, row) && row.data() == first + 1);
        assert(v::call_bound(read, v::watch(std::as_const(image)), 1, 1, row));
        assert(row.data() == first + 1);
        assert(v::call_bound(read, v::watch(pixels), 0, 1, row));
        assert(row.data() == pixels.data());
    }

    vive::slot_state store;
    struct Album {
        vv_slot_state *store;
        bool publish(vive::buffer<uint32_t> data) const noexcept {
            return v::vive_save_image(store, data);
        }
    } album{store.get()};
    const auto port = v::callback<vv_obj_ImagePort>(album);
    assert(v::vive_publish_image(&port, image) && image.empty());
    for (auto recolor : {&vive_recolor, vive::entry<vive_recolor>}) {
        vive::slot_state vacant;
        uint32_t previous = 29;
        assert(!recolor(vacant.get(), 0, 5, &previous) && previous == 29);
        assert(recolor(store.get(), 0, 61, &previous) && previous == 0);
        assert(!recolor(store.get(), 3, 5, &previous) && previous == 0);
        assert(recolor(store.get(), 0, 0, &previous) && previous == 61);
    }
    assert(!v::vive_save_image(store.get(), pixels));
    assert(std::as_const(pixels)[0] == 19);
    // The occupied album refuses the second image. Its owner dies in publish.
    assert(!v::vive_publish_image(&port, pixels) && pixels.empty());

    v::slice<uint32_t> part;
    auto handle = std::as_const(store).get();
    uint64_t room = 0;
    assert(vive_image_capacity(handle, 0, &room) && room == capacity);
    assert(!vive_image_capacity(handle, UINT64_MAX, &room) && room == capacity);
    vive::slot_state other;
    assert(!vive_image_capacity(other.get(), 0, &room) && !other.get()->drop);
    assert(vive_queue(other.get(), 1, 21, &room));
    assert(!v::vive_project(other.get(), 0, 0, part));
    assert(v::vive_project(handle, 1, 2, part));
    assert(!v::vive_project(handle, 2, 2, part));
    std::span<const uint32_t> row = part;
    assert(row.data() == first + 1);
    assert(row.size() == 2 && row[0] == 27 && row[1] == 0);
}

static void check_pinned_image() {
    namespace v = vive::borrowed;
    auto blank = [] {
        vv_val_Image value;
        assert(v::vive_new_image(value) && v::vive_resize_image(value, 1));
        return value;
    };
    auto image = [&](uint32_t color) {
        auto value = blank();
        assert(v::vive_paint_pixel(value, 0, color));
        return vive::local_shared{std::move(value)};
    };
    auto current = image(5), replacement = image(7);
    auto pin = current;
    assert(!current.edit());
    auto read = [&]() noexcept -> const vv_val_Image& {
        current = std::move(replacement);
        return *pin;
    };
    const auto album = v::callback<vv_obj_Album>(read);
    uint32_t color;
    assert(v::vive_first_pixel(&album, &color) && color == 5);
    auto* before = &*pin;
    try {
        auto edit = pin.edit();
        assert(edit && !pin && &*edit == before);
        assert(v::vive_paint_pixel(*edit, 0, 9));
        throw 1;
    } catch (int) {}
    v::slice<uint32_t> row;
    assert(v::vive_row(*pin, 0, 1, row) && row[0] == 9);
    {
        auto edit = current.edit();
        current = pin;
        assert(v::vive_row(*edit, 0, 1, row) && row[0] == 7);
    }
    assert(current == pin && !pin.edit());

    // Both old handles disappear during construction. The row still belongs
    // to the selected image until the new one is published.
    current.update([&] {
        pin = {};
        current = image(21);
        return blank();
    }, [&](auto& next, auto refs, const auto& prior) {
        assert(refs == 2 && v::vive_row(*prior, 0, 1, row));
        return v::vive_paint_pixel(next, 0, row[0] + 1);
    });
    assert(v::vive_row(*current, 0, 1, row) && row[0] == 10);
    before = &*current;
    current.update(blank, [&](auto& target, auto refs, const auto& prior) {
        assert(refs == 1 && !prior && &target == before);
        return v::vive_paint_pixel(target, 0, 15);
    });
    pin = current;
    current.update(blank, [&](auto&, auto, const auto&) {
        current = image(29);
        return false;
    });
    assert(v::vive_row(*current, 0, 1, row) && row[0] == 29);
    assert(v::vive_row(*pin, 0, 1, row) && row[0] == 15);
}

static void check_value_owner() {
    namespace v = vive::borrowed;
    vv_val_Queue queue;
    uint64_t item;
    assert(v::vive_new_queue(queue) && v::vive_operate(queue, 1, 41, &item));
    assert(v::vive_operate(queue, 0, 0, &item) && item == 41);

    vv_val_Image image;
    static_assert(!std::is_copy_constructible_v<vv_val_Image>);
    vive::bound_call<&vive_new_image> create;
    vive::bound_call<&vive_resize_image> resize;
    v::slice<uint32_t> row;
    assert(v::bind(create, image) && v::bind(resize, image));
    assert(!resize(1) && create() && resize(1));
    assert(!create() && v::vive_row(image, 0, 1, row));
    const auto *saved = row.data();
    auto current = [&]() noexcept -> vive::returns<vv_obj_Album>::call_current { return image; };
    const auto album = v::callback<vv_obj_Album>(current);
    uint32_t pixel = 99;
    assert(v::vive_first_pixel(&album, &pixel) && !pixel);
    assert(v::vive_paint_pixel(image, 0, 29));
    assert(!v::vive_paint_pixel(image, 1, 37));
    assert(v::vive_row(image, 0, 1, row) && row.data() == saved && row[0] == 29);
    auto moved = std::move(image);
    assert(!vive::entry<v::vive_first_pixel>(&album, &pixel));
    assert(!resize(1) && vive::entry<v::vive_row>(moved, 0, 1, row) && row.data() == saved);
    assert(create() && resize(2) && !resize(0) && !resize(1));
    assert(create() && vive::entry<v::vive_resize_image>(image, 2));
    assert(vive::entry<v::vive_first_pixel>(&album, &pixel));
    image = vv_val_Image{};
    assert(!resize(1) && create());
    image.reset();
    assert(!resize(1));

    // Neither entry needs a definition of release_image_pin to read the count.
    class Empty {
        friend struct vive::methods<vv_obj_Catalog>;
        uint64_t count() const noexcept { return 0; }
        bool cover(vv_read_Cover*) const noexcept { return false; }
    } empty;
    const auto catalog = v::callback<vv_obj_Catalog>(empty);
    uint64_t count = 1;
    assert(v::vive_image_count(&catalog, &count) && !count);
    assert((vive_image_count)(&catalog, &count) && !count);

    auto receive = [](vive::buffer<uint32_t> pixels) noexcept { return pixels.empty(); };
    const auto host = v::callback<vv_obj_ImagePort>(receive);
    assert(vive::entry<v::vive_publish_new>(&host, 19));
}

static unsigned released[6];
extern "C" void release_ticket(uint64_t id) { ++released[id]; }

static void check_tickets() {
    namespace v = vive::borrowed;
    static_assert(!std::is_invocable_v<decltype(v::vive_advance_ticket),
                                      vv_val_Ticket&, vv_val_Ticket&, uint64_t>);
    vv_val_Ticket current, newer;
    assert(v::vive_issue_ticket(4, newer));
    assert(!v::vive_advance_ticket(current, std::move(newer), 3));
    assert(!v::vive_advance_ticket(newer, std::move(newer), 4));
    assert(v::vive_issue_ticket(3, current));

    vive::bound_call<&vive_advance_ticket> advance;
    static_assert(!std::is_invocable_v<decltype(advance), uint64_t>);
    assert(v::bind(advance, current, newer));
    // A mismatch leaves both owners live with their original disposers.
    assert(!v::call(advance, std::move(newer), 4));
    assert(current && newer && !released[3] && !released[4]);
    assert(v::call(advance, std::move(newer), 3) && released[3] == 1);
    assert(current && !newer);
    assert(!v::call(advance, std::move(newer), 4) && !released[4]);
    // A backwards transfer faults and retires both owners.
    assert(v::vive_issue_ticket(3, newer));
    assert(!v::call_bound(advance, current, std::move(newer), 4));
    assert(!current && !newer && released[3] == 2 && released[4] == 1);

    vv_owned_Ticket foreign{};
    foreign.drop = [](auto*) { assert(false); };
    assert(!vive_redeem_ticket(&foreign, 0) && foreign.drop);
    assert(v::vive_issue_ticket(4, newer));
    assert(!v::vive_redeem_ticket(std::move(newer), 3) && released[4] == 2);
}

static void check_print() {
    namespace v = vive::borrowed;
    vive::types::Print saved;
    auto submit = [&](uint64_t page, vv_val_Print job) {
        assert(v::get_if<v::vive_print_number>(job) == page);
        if (page >= 2) throw page;
        if (page == 1) saved = std::move(job);
        return page == 0;
    };
    v::host_calls calls(submit);
    const auto port = calls.bind<vv_obj_Printer>();
    assert(vive_print_page(&port, 0) && released[0] == 1);
    assert(!(vive_print_page)(&port, 1) && !released[1]);
    calls.rethrow();
    {
        auto outer = calls.scope();
        assert(!vive_print_page(&port, 2) && released[2] == 1);
        try {
            auto inner = calls.scope();
            assert(!vive_print_page(&port, 3));
            assert(!vive_print_page(&port, 2));
            calls.rethrow();
            assert(false);
        } catch (uint64_t page) { assert(page == 3); }
        try { calls.rethrow(); assert(false); }
        catch (uint64_t page) { assert(page == 2); }
        calls.rethrow();
        assert(!vive_print_page(&port, 2)); // Handle the refusal without rethrowing.
    }
    calls.rethrow();

    uint64_t number = 0;
    vv_ref_Print whole = saved;
    vv_ref_Ticket ticket;
    static_assert(!std::is_constructible_v<vv_ref_Print, vv_val_Print&&>);
    auto receipt = [&]() noexcept { return std::pair{whole, ticket}; };
    const auto ledger = v::callback<vv_obj_Ledger>(receipt);
    assert(!v::vive_verify_print(&ledger, &number));
    ticket = v::get_if<v::vive_print_parts>(saved, whole).value();
    assert(v::vive_verify_print(&ledger, &number) && number == 1);
    bool accept = false;
    auto review = [&](vv_ref_Print job) noexcept -> std::optional<uint64_t> {
        assert(!v::vive_match_pages(saved, job));
        const auto page = v::get_if<v::vive_print_number>(job);
        assert(page == 1);
        if (!accept) return {};
        return page;
    };
    const auto reader = v::callback<vv_obj_PrintReaderIO>(review);
    const auto index = v::get_if<v::vive_sheet_index>(saved, 4);
    assert(index == UINT64_MAX - 1);
    vive::bound_call<&vive_reviewed_sheet> sheet;
    uint64_t observed = 17;
    assert(!v::call_bound(sheet, &reader, v::watch(saved), 4, &observed) && observed == 17);
    uint64_t page = 17;
    assert(!v::vive_review_print(&reader, &ledger, &page) && page == 17);
    accept = true;
    assert(v::vive_review_print(&reader, &ledger, &page) && page == 1 && !released[1]);
    assert(v::call_bound(sheet, &reader, v::watch(saved), 4, &observed) && observed == index);

    auto forward = [&]() noexcept { return v::get_if<v::vive_print_parts>(saved); };
    const auto forwarded = v::callback<vv_obj_Ledger>(forward);
    assert(v::vive_verify_print(&forwarded, &number) && number == 1);
    assert(v::vive_print_parts(saved, whole, ticket));
    vive::call_site<&vive_print_parts> site;
    assert(v::call(site, saved, whole, ticket) && v::vive_print_number(whole, &number));

    vive::bound_call<&vive_print_parts> parts;
    vv_ref_Print selected = saved;
    assert(v::bind(parts, selected, whole, ticket) && parts());
    selected = {};
    assert(parts() && !v::call_bound(parts, v::watch(selected), whole, ticket));
    assert(v::call_bound(parts, v::watch(saved), whole, ticket));
    assert(v::vive_verify_print(&ledger, &number) && number == 1);

    vv_owned_Print foreign{};
    foreign.drop = [](auto*) {};
    assert(!vive_print_number(vv_borrow_Print(&foreign), &number) && number == 1);

    vv_val_Image image;
    assert(v::vive_new_image(image));
    bool fault = false;
    auto next = [&](vv_value_Image_loan* loan) noexcept -> vive::returns<vv_obj_Desk>::call_next {
        if (fault)
            assert(!v::with_loan(image, loan, [](auto row) { return v::vive_resize_image(row, 0); }));
        return std::move(saved);
    };
    const auto desk = v::callback<vv_obj_Desk>(next);
    assert(v::vive_collect_print(&desk, image, &number) && number == 1 && released[1] == 1);
    // A moved-from owner cannot satisfy a second request.
    assert(!parts() && !v::get_if<v::vive_print_parts>(saved, whole));
    assert(!v::vive_verify_print(&forwarded, &number));
    assert(!v::vive_collect_print(&desk, image, &number) && released[1] == 1);
    assert(!vive_print_page(&port, 1));
    fault = true;
    number = 99;
    assert(!v::vive_collect_print(&desk, image, &number) && number == 99 && released[1] == 2);
    assert(!v::vive_resize_image(image, 1));
}

static void check_spread() {
    namespace v = vive::borrowed;
    auto repaint = [](auto left, auto right, uint64_t count) {
        auto edit = [&](vv_value_Image_loan *a, vv_value_Image_loan *b, uint64_t n) noexcept {
            auto grow = [=](auto image) { return v::vive_resize_image(image, n); };
            assert(!v::with_loan(left, b, grow));
            if (!n) {
                assert(!v::with_loan(right, b, grow));
                assert(!v::with_loan(right, b, [](auto) { return true; }));
                return true; // A nested fault still retires both images.
            }
            return v::with_loan(left, a, grow) && v::with_loan(right, b, grow) && n != 3;
        };
        const auto nested = v::callback<vv_obj_Studio>(edit);
        assert(!v::vive_paint_images(&nested, left, left, count));
        return v::vive_paint_images(&nested, left, right, count);
    };
    auto paint = [&](vv_value_Image_loan *a, vv_value_Image_loan *b, uint64_t n) noexcept {
        bool ok = v::with_loan(a, [&](auto left) {
            return v::with_loan(b, [&](auto right) { return repaint(left, right, n); });
        });
        if (!n) assert(!v::with_loan(a, [](auto) { return true; }));
        return ok;
    };
    const auto studio = v::callback<vv_obj_Studio>(paint);
    vv_val_Spread pages;
    uint64_t size = 0;
    assert(v::vive_new_spread(pages));
    assert(!v::vive_paint_spread(&studio, pages, 3, &size));
    assert(v::vive_paint_spread(&studio, pages, 1, &size) && size == 6);
    assert(!v::vive_paint_spread(&studio, pages, 0, &size));
    assert(!v::vive_paint_spread(&studio, pages, 1, &size));
    assert(v::vive_new_spread(pages));
}

static void check_jobs() {
    namespace v = vive::borrowed;
    vv_buf_Job jobs;
    for (unsigned i = 0; i != 19; ++i) {
        assert(v::vive_put_mark(jobs, i, vv_obj_Stamp{{i}, {i * 3u}}));
        assert(v::vive_put_range(jobs, i, vv_obj_Range{{i}, {i + 17u}}));
    }
    const auto queue = std::move(jobs);
    vv_obj_Counts counts{};
    for (size_t i = 0; i != queue.size(); ++i)
        assert(v::vive_tally(queue, i, &counts));
    assert(!v::vive_tally(queue, queue.size(), &counts));
    const auto &totals = counts.field_totals.data;
    assert(totals[0] == 10 && totals[1] == 10 && totals[2] == 9 && totals[3] == 9);
    auto *stamp = v::get_if<v::vive_get_mark>(queue, 34);
    assert(stamp && stamp->field_tick == 51);
    const vv_obj_Stamp *external;
    assert((&v::vive_get_mark)(queue, 34, &external) && external == stamp);
    assert(!v::get_if<v::vive_get_mark>(queue, queue.size()));
    assert(!v::get_if<v::vive_get_mark>(queue, 35));
    vive::bound_call<&vive_get_range> read;
    const vv_obj_Range *range;
    assert(v::call_bound(read, v::watch(queue), 35, &range) && range->field_last == 34);
    assert(!v::call_bound(read, v::watch(jobs), 35, &range));

    vv_val_Payload body;
    uint64_t key, tick = 91;
    assert(!v::vive_deadline(body, &tick) && tick == 91);
    assert(v::vive_put_mark(jobs, 6, vv_obj_Stamp{{0}, {24}}));
    assert(v::vive_pop_job(jobs, &key, body) && key == 6);
    auto saved = body;
    vive::bound_call<&vive_pop_job> pop;
    assert(!v::call_bound(pop, v::watch(jobs), &key, v::watch(body)));
    assert(v::vive_deadline(body, &tick) && tick == 24);
    assert(v::vive_put_range(jobs, 7, vv_obj_Range{{30}, {45}}));
    assert(v::call_bound(pop, v::watch(jobs), &key, v::watch(body)) && key == 7);
    jobs.reset();
    assert(v::vive_deadline(body, &tick) && tick == 45);
    assert(v::vive_deadline(saved, &tick) && tick == 24);
    vv_snapshot_Payload invalid{};
    invalid.ready = 1;
    invalid.value.tag = 2;
    assert(!vive_deadline(&invalid, &tick) && tick == 24);
    assert(!v::vive_claim(true, body, std::move(body), &tick));
    assert(!v::vive_claim(false, saved, std::move(body), &tick));
    assert(v::vive_deadline(saved, &tick) && tick == 24);
    assert(v::vive_claim(true, saved, std::move(body), &tick) && tick == 24);
    assert(!v::vive_deadline(body, &tick));

    vv_val_Ticket ticket;
    assert(v::vive_issue_ticket(5, ticket));
    body = saved;
    assert(!v::vive_redeem_job(false, std::move(ticket), std::move(body)));
    assert(ticket && !released[5] && !v::vive_deadline(body, &tick));
    vive::bound_call<&vive_redeem_job> redeem;
    assert(v::bind(redeem, ticket, saved));
    assert(v::call(redeem, true, std::move(ticket), std::move(saved)));
    assert(!ticket && released[5] == 1 && v::vive_deadline(saved, &tick) && tick == 24);
}

extern "C" void check_c_frames(void);

int main(int argc, char **) {
    check_c_frames();
    check_jobs();
    check_value_owner();
    check_pinned_image();
    check_tickets();
    assert(released[3] == 2 && released[4] == 2);
    check_print();
    check_spread();
    vive::call_site<&vive_append_pair> pair;
    vive::call_site<&vive_copy_byte> copy;
    check_pair(vive_append_pair);
    check_pair(pair);
    vive::bound_call<&vive_append_pair> bound;
    auto invoke = [&](auto... args) { return vive::borrowed::call_bound(bound, args...); };
    check_pair(invoke);
    check_bytes(vive_copy_byte);
    check_bytes(copy);
    check_bound_calls();
    check_actions();
    check_reborrow();
    check_dispatch();
    check_image();
    check_typed_paint();
    check_paint(vive_paint_rows);
    check_paint(vive::entry<vive_paint_rows>);
    check_visit(vive_visit_queue);
    check_visit(vive::entry<vive_visit_queue>);
    check_label(vive_queue_label);
    check_label(vive::entry<vive_queue_label>);

    {
        namespace v = vive::borrowed;
        static_assert(!std::is_invocable_v<decltype(&v::vive_copy_byte),
                      std::string_view, std::string_view, vv_obj_Key*, uint64_t*>);
        static_assert(!std::is_invocable_v<decltype(&v::vive_suffix),
                      std::array<uint8_t, 4>, uint64_t, v::slice<uint8_t>&>);
        std::array<uint8_t, 4> row{4, 5, 6, 7};
        using Row = decltype(row);
        static_assert(!StampedRow<Row, float, int, double>);
        static_assert(!StampedRow<Row&, double, int, double>);
        static_assert(!StampedRow<Row&, float, double, double>);
        static_assert(!StampedRow<Row&, float, int, uint64_t>);
        auto gain = std::bit_cast<float>(uint32_t{0x7f800123});
        auto result = v::get_if<v::vive_stamped_row>(v::values, row, gain, 2, -0.0);
        assert(result);
        auto [item, scale, time, rest] = *result;
        assert(item == 6 && rest.data() == row.data() + 2 && rest.size() == 2);
        assert(std::bit_cast<uint32_t>(scale) == 0x7f800123);
        assert(std::bit_cast<uint64_t>(time) == (uint64_t{1} << 63));
        assert(!v::get_if<v::vive_stamped_row>(v::values, row, gain, 4, 0.0));
        assert(v::get_if<v::vive_selected_byte>(v::values, row, 2, gain) == row.data() + 2);
        assert(!v::get_if<v::vive_selected_byte>(v::values, row, 2, 0.f));
        auto suffix = v::get_if<v::vive_suffix>(row, 2);
        assert(suffix && suffix->data() == row.data() + 2 && suffix->size() == 2);
        vv_obj_Key index{};
        uint8_t bytes[] = {99};
        assert(v::get_if<v::vive_selected_byte>(v::values, bytes, 0, gain) == bytes);
        uint64_t value = 99;
        std::string_view input("a\0b", 3);
        index.field_index = 1;
        constexpr auto copy_slice = vive::entry<v::vive_copy_byte>;
        static_assert(copy_slice == &v::VIVE_INLINE_FN(vive_copy_byte));
        assert(copy_slice(std::span(bytes), input, &index, &value) && bytes[0] == 0 && value == 0);
        index.field_index = 2;
        assert(v::get_if<v::vive_copy_byte>(bytes, std::span(input), &index) == 'b' && bytes[0] == 'b');
        assert(!v::get_if<v::vive_copy_byte>(bytes, bytes, &index) && bytes[0] == 'b');
        assert(v::call(copy, bytes, input, &index, &value) && value == 'b');
        assert(!v::call(copy, bytes, input.substr(0, 2), &index, &value) && value == 'b');
        uint32_t word[] = {0x12345678};
        auto raw = v::bytes(std::span<const uint32_t>(word));
        static_assert(std::is_same_v<decltype(raw), std::span<const std::byte>>);
        assert(v::vive_copy_byte({bytes, 1}, raw, &index, &value) && bytes[0] == uint8_t(raw[2]));
        assert(v::call(copy, v::bytes(word), input, &index, &value));
        assert(raw[0] == std::byte{'b'});
        assert(v::vive_copy_byte({}, {}, &index, &value) && value == 2);
    }

    // Moving a warm site can make an otherwise unchanged range alias the site.
    vive::call_site<&vive_copy_byte> moved;
    auto src = reinterpret_cast<const uint8_t *>(&moved);
    vv_obj_Key key{};
    uint8_t dst = 1;
    uint64_t out = 2;
    assert(copy(&dst, 1, src, 1, &key, &out));
    moved = std::move(copy);
    assert(!moved(&dst, 1, src, 1, &key, &out));

    vive::slot_state queue;
    uint64_t value = 99;
    assert(!vive_take_note(queue.get(), &value));
    static_assert(&vive::borrowed::vive_queue == &vive_queue);
    constexpr auto length = vive::entry<vive::borrowed::vive_length_if>;
    assert(!length(queue.get(), 0, &value) && value == 99);
    queue.reset();
    assert(vive::borrowed::vive_length_if(queue.get(), 0, &value) && value == 0);
    assert(!vive_take_note(queue.get(), &value));
    assert(!vive_length_if(queue.get(), 1, &value) && value == 0);
    assert(vive_queue(queue.get(), 1, 21, &value));
    assert(vive_length_if(queue.get(), 0, &value) && value == 0);
    assert(length_elsewhere(queue.get(), &value) && value == 1);
    uint64_t room;
    assert(vive_queue_capacity(queue.get(), &room) && room >= 1);
    assert(!vive_length_if(queue.get(), 2, &value) && value == 1);
    assert(queue.get()->failed && !queue.get()->drop);
    queue.reset();
    for (unsigned i = 0; i < 17; ++i)
        assert(vive_queue(queue.get(), 1, i, &value));
    assert(vive_reserve(queue.get(), 2) == (argc == 2));
    assert(!vive_reserve(queue.get(), UINT64_MAX));
    for (unsigned i = 0; i < 17; ++i)
        assert(vive_pop(queue.get(), &value) && value == i);
    assert(!vive_pop(queue.get(), &value) && value == 16);
    assert(vive_queue(queue.get(), 1, 42, &value));
    vive::slot_state saved(std::move(queue));
    assert(vive_queue(queue.get(), 1, 9, &value));
    queue = std::move(saved);
    assert(vive_pop(queue.get(), &value) && value == 42);
    queue.reset();
    assert(vive_queue(queue.get(), 1, 7, &value));
}
