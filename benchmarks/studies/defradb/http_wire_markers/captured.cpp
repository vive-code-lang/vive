#include <array>
#include <charconv>
#include <cstdint>
#include <string_view>

// These controls implement the two complete reqwest wire forms in the recorded tape.
using Fields = std::array<uint64_t, 10>;

static bool parse(std::string_view wire, std::string_view expected, Fields& out) {
    auto take = [](std::string_view& text, std::string_view token) {
        if (!text.starts_with(token)) return false;
        text.remove_prefix(token.size());
        return true;
    };
    auto line_end = wire.find("\r\n");
    if (line_end == wire.npos) return false;
    auto line = wire.substr(0, line_end);
    uint64_t method;
    if (take(line, "PATCH ")) method = 3;
    else if (take(line, "DELETE ")) method = 4;
    else return false;
    if (!take(line, "/api/v0/collections/")) return false;
    auto name_at = static_cast<uint64_t>(line.data() - wire.data());
    auto separator = line.find("/document/");
    if (separator == 0 || separator == line.npos) return false;
    auto name = line.substr(0, separator);
    if (!expected.empty() && expected != name) return false;
    line.remove_prefix(separator + std::string_view("/document/").size());
    auto id_at = static_cast<uint64_t>(line.data() - wire.data());
    auto id_len = line.find(' ');
    if (id_len == 0 || id_len == line.npos || line.substr(id_len) != " HTTP/1.1") return false;

    auto headers = wire.substr(line_end + 2);
    uint64_t length = 0;
    bool has_length = false;
    for (;;) {
        auto end = headers.find("\r\n");
        if (end == headers.npos) return false;
        auto field = headers.substr(0, end);
        headers.remove_prefix(end + 2);
        if (field.empty()) break;
        if (take(field, "content-length: ")) {
            if (has_length) return false;
            auto number = std::from_chars(field.data(), field.data() + field.size(), length);
            if (number.ec != std::errc{} || number.ptr != field.data() + field.size()) return false;
            has_length = true;
        } else if (field.find(':') == field.npos) return false;
    }
    if (headers.size() != length || (method == 3 && !has_length)) return false;
    out = {method, id_at, id_len, static_cast<uint64_t>(headers.data() - wire.data()),
           length, 0, 0, 0, name_at, name.size()};
    return true;
}

extern "C" bool vive_natural_http_request(
    const uint8_t* wire, size_t length,
    const uint8_t* collection, size_t collection_length,
    uint64_t* method,
    uint64_t* id_at,
    uint64_t* id_len,
    uint64_t* body_at,
    uint64_t* body_len) {
    Fields fields;
    if (!parse({reinterpret_cast<const char*>(wire), length},
               std::string_view(reinterpret_cast<const char*>(collection), collection_length), fields)) return false;
    *method = fields[0];
    *id_at = fields[1];
    *id_len = fields[2];
    *body_at = fields[3];
    *body_len = fields[4];
    return true;
}

extern "C" bool vive_natural_http_stock_request(
    const uint8_t* wire, size_t length,
    const uint8_t* collection, size_t collection_length,
    uint64_t* method,
    uint64_t* id_at,
    uint64_t* id_len,
    uint64_t* body_at,
    uint64_t* body_len,
    uint64_t* show_deleted,
    uint64_t* selector_at,
    uint64_t* selector_len) {
    Fields fields;
    if (!parse({reinterpret_cast<const char*>(wire), length},
               std::string_view(reinterpret_cast<const char*>(collection), collection_length), fields)) return false;
    *method = fields[0];
    *id_at = fields[1];
    *id_len = fields[2];
    *body_at = fields[3];
    *body_len = fields[4];
    *show_deleted = fields[5];
    *selector_at = fields[6];
    *selector_len = fields[7];
    return true;
}

extern "C" bool vive_natural_http_dynamic_request(
    const uint8_t* wire, size_t length,
    uint64_t* method,
    uint64_t* id_at,
    uint64_t* id_len,
    uint64_t* body_at,
    uint64_t* body_len,
    uint64_t* show_deleted,
    uint64_t* selector_at,
    uint64_t* selector_len,
    uint64_t* name_at,
    uint64_t* name_len) {
    Fields fields;
    if (!parse({reinterpret_cast<const char*>(wire), length},
               std::string_view{}, fields)) return false;
    *method = fields[0];
    *id_at = fields[1];
    *id_len = fields[2];
    *body_at = fields[3];
    *body_len = fields[4];
    *show_deleted = fields[5];
    *selector_at = fields[6];
    *selector_len = fields[7];
    *name_at = fields[8];
    *name_len = fields[9];
    return true;
}
