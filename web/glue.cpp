// The small piece between JavaScript and Lean's compiled code. It passes the text in, calls `TxReader.web`
// (web/WebReader.lean) and passes the answer out. It decides nothing about transactions.
//
// It also takes the place of runtime/init_module.cpp and runtime/io.cpp of Lean: the page has no files, processes, sockets or
// threads, so those parts of the runtime are neither linked nor started. The few names of them that the rest of the runtime
// mentions are here and stop the program, so that reaching one is an error and never a wrong answer.
#include <cstdlib>
#include <lean/lean.h>
#include "runtime/alloc.h"
#include "runtime/debug.h"
#include "runtime/object.h"
#include "runtime/thread.h"
#include "runtime/mutex.h"

#define EXPORT(name) __attribute__((export_name(name)))

extern "C" lean_object * initialize_tx_x2dreader_x2dlean_WebReader(uint8_t builtin);
extern "C" lean_object * tx_reader_web(uint8_t message_only, lean_object * raw);
extern "C" void lean_set_exit_on_panic(bool flag);
extern "C" void lean_set_panic_messages(bool flag);

static bool g_started = false;

// Called by the start code of every module.
extern "C" void lean_initialize_runtime_module() {
    if (g_started) return;
    g_started = true;
    lean::initialize_alloc();
    lean::initialize_debug();
    lean::initialize_object();
    lean::initialize_thread();
    lean::initialize_mutex();
}

extern "C" lean_object * lean_io_eprintln(lean_object *) { abort(); }

extern "C" {

// Once, before anything else.
EXPORT("reader_start") void reader_start() {
    // A Lean panic normally prints a message and goes on with a default value. Here it ends the program.
    lean_set_exit_on_panic(true);
    lean_set_panic_messages(false);
    lean_object * result = initialize_tx_x2dreader_x2dlean_WebReader(1);
    if (!lean_io_result_is_ok(result)) abort();
    lean_dec_ref(result);
}

// Room for `size` bytes of UTF-8 text, which JavaScript fills.
EXPORT("reader_room") char * reader_room(size_t size) {
    char * room = static_cast<char *>(malloc(size + 1));
    if (room == nullptr) abort();
    return room;
}

// Reads the text in `room` and frees it. The answer is a Lean string.
EXPORT("reader_read") lean_object * reader_read(char * room, size_t size, int message_only) {
    lean_object * raw = lean_mk_string_from_bytes(room, size);
    free(room);
    return tx_reader_web(message_only != 0, raw);
}

EXPORT("reader_bytes") char const * reader_bytes(lean_object * answer) { return lean_string_cstr(answer); }

// Without the zero at the end.
EXPORT("reader_size") size_t reader_size(lean_object * answer) { return lean_string_size(answer) - 1; }

EXPORT("reader_free") void reader_free(lean_object * answer) { lean_dec(answer); }

// For web/check.mjs only: what happens on a Lean panic. Must never return.
EXPORT("reader_panic") void reader_panic() { lean_dec(lean_panic_fn(lean_box(0), lean_mk_string("a test"))); }

}
