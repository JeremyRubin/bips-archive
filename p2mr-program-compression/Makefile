LAKE ?= lake
NM ?= nm
CFLAGS ?= -O2

WARN := -std=c11 -Wall -Wextra -Werror

.PHONY: check proofs test
check: proofs test

proofs:
	$(LAKE) build

build:
	mkdir -p $@

build/codec-test: native/codec_test.c native/lz4.c native/lz4.h native/lz4_window.h native/lz4_scalar.h | build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) $(LDFLAGS) $(filter %.c,$^) -o $@

test: build/codec-test
	$(NM) -u $< > build/codec-test.imports
	@if grep -E '[[:space:]]_?(malloc|calloc|realloc|reallocarray|aligned_alloc|posix_memalign|valloc|pvalloc|lean_alloc[^[:space:]]*)($$|@)' build/codec-test.imports; then \
	    echo "The C codec imports an allocator" >&2; exit 1; \
	fi
	./$<
