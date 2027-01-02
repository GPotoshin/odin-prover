# --- Z3 ---------------------------------------------------------------------
# z3/z3.odin does `foreign import z3 "libz3.a"`, so the build needs a libz3.a
# reachable as z3/libz3.a. The tracked z3/libz3.a is a symlink to one machine's
# install and is broken on every other machine, so `make` runs z3-check first:
# if z3/libz3.a already resolves it is used as is; otherwise the usual install
# locations are searched and the first libz3.a found is symlinked into z3/;
# if none is found, make stops with download instructions and nothing builds.
# Developed against Z3 5.1.0; other versions are untested.
# Override the search list:  make Z3_CANDIDATES=/path/to/libz3.a
Z3_CANDIDATES ?= \
	$(wildcard /usr/local/Paquets/z3-*/bin/libz3.a) \
	$(wildcard /usr/local/Paquets/z3-*/lib/libz3.a) \
	/opt/homebrew/opt/z3/lib/libz3.a \
	/opt/homebrew/lib/libz3.a \
	/usr/local/lib/libz3.a \
	/opt/local/lib/libz3.a \
	/usr/lib/libz3.a \
	$(HOME)/lib/libz3.a

.PHONY: z3-check
z3-check:
	@set -e; \
	if [ -e z3/libz3.a ]; then \
		echo "z3: ok, z3/libz3.a resolves"; \
		exit 0; \
	fi; \
	for c in $(Z3_CANDIDATES); do \
		if [ -e "$$c" ]; then \
			ln -sf "$$c" z3/libz3.a; \
			echo "z3: linked z3/libz3.a -> $$c"; \
			exit 0; \
		fi; \
	done; \
	echo "z3: ERROR: no libz3.a found, and z3/libz3.a does not resolve."; \
	echo "z3: 1prover links Z3 statically through z3/libz3.a (see z3/z3.odin)."; \
	echo "z3: Install Z3 5.1 from https://github.com/Z3Prover/z3/releases (the binary"; \
	echo "z3: packages ship bin/libz3.a), then either:"; \
	echo "z3:   cp /path/to/z3/bin/libz3.a z3/libz3.a"; \
	echo "z3:   ln -s /path/to/z3/bin/libz3.a z3/libz3.a"; \
	echo "z3: or point the build at it: make Z3_CANDIDATES=/path/to/libz3.a"; \
	exit 1

1prover: $(wildcard *.odin learning/* running/*) built_in.1prover z3/z3.odin Makefile | z3-check
	odin build . -extra-linker-flags:"-lc++" -out:1prover
	codesign -s - -f ./1prover

# Takes a lot longer to build, and loads the files three times as fast. The proofs take as long, that is mostly Z3.
.PHONY: release
release: z3-check
	odin build . -o:speed -extra-linker-flags:"-lc++" -out:1prover
	codesign -s - -f ./1prover

# The negative controls must all be present and stay unproved, even
# when the example generator and automatic lemmas are disabled.
.PHONY: wrong
wrong: 1prover
	@python3 test/verdicts.py --negative --workers 4 -b 60000 -t 900

# Everything in test/, compared with what the notes say is still open. Writes test/STATUS.md if they agree. About seven minutes.
# `make verdicts VERDICTS_ARGS="--only test/toccata/ropes"` for one folder, and --accept writes what isn't proved into the notes.
VERDICTS_ARGS ?= --write -j 2 --workers 4 -b 20000
.PHONY: verdicts
verdicts: 1prover
	python3 test/verdicts.py $(VERDICTS_ARGS)

# The unit tests of 1prover, and of the exact arithmetic of its runs.
.PHONY: units
units: z3-check
	odin test . -extra-linker-flags:"-lc++" -out:units
	odin test running -define:ODIN_TEST_THREADS=1 -out:units
	rm -f units

# What 1prover does with small programs that Odin runs too, with mistakes, flags, its cache and its own source. See checks/run.py.
# `make checks CHECKS="floats heap"` for some of them.
.PHONY: checks
checks: 1prover
	python3 checks/run.py ./1prover $(CHECKS)

# The prover's own source, proved by itself. Every sidecar target must prove, and the two
# trusted SIMD byte searches are the only ones allowed to say so. Also runs the per-file,
# combined and overlapping inventories, with the cache disabled.
.PHONY: self
self: 1prover
	sh 1prover_formalisation/check.sh ./1prover
