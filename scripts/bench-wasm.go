package main

import (
	"context"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"time"

	"github.com/tetratelabs/wazero"
)

func refPi(limit int) []uint64 {
	comp := make([]bool, limit+1)
	pi := make([]uint64, limit+1)
	var cnt uint64
	for i := 2; i <= limit; i++ {
		if !comp[i] {
			cnt++
			if i*i <= limit {
				for j := i * i; j <= limit; j += i {
					comp[j] = true
				}
			}
		}
		pi[i] = cnt
	}
	return pi
}

func verifyAll(ctx context.Context, r wazero.Runtime, compiled wazero.CompiledModule, label string) {
	piSmall := refPi(2000)
	check := func(n uint64, want uint64) {
		mod, err := r.InstantiateModule(ctx, compiled, wazero.NewModuleConfig().WithName(""))
		if err != nil {
			panic(err)
		}
		res, err := mod.ExportedFunction("solve").Call(ctx, n)
		if err != nil {
			panic(err)
		}
		mod.Close(ctx)
		if res[0] != want {
			panic(fmt.Sprintf("%s: pi(%d) got %d want %d", label, n, res[0], want))
		}
	}
	for n := uint64(0); n <= 2000; n++ {
		check(n, piSmall[n])
	}
	exact := [][2]uint64{
		{2309, 343}, {2310, 343}, {2311, 344},
		{10000, 1229}, {30029, 3248}, {30030, 3248}, {30031, 3248},
		{100000, 9592}, {510510, 42331},
		{1000000, 78498}, {5000000, 348513},
		{9999990, 664578}, {9999991, 664579}, {9999999, 664579}, {10000000, 664579},
	}
	for _, tc := range exact {
		check(tc[0], tc[1])
	}
}

func runMode(paths []string, interp bool, trials int) {
	ctx := context.Background()
	mode := "compiler"
	if interp {
		mode = "interpreter"
	}
	checkInputs := []uint64{
		0, 1, 2, 3, 10, 100, 1000, 10000,
		100000, 500000, 1000000, 2500000, 5000000, 7500000, 9999991, 10000000,
	}
	fmt.Printf("=== wazero v1 (%s, %d trials, 16 check + 5 timed pairs of fresh instances) ===\n", mode, trials)
	for _, p := range paths {
		wasmBytes, err := os.ReadFile(p)
		if err != nil {
			panic(err)
		}
		medians := make([]float64, trials)
		for t := 0; t < trials; t++ {
			runtime.GC()
			var cfg wazero.RuntimeConfig
			if interp {
				cfg = wazero.NewRuntimeConfigInterpreter()
			} else {
				cfg = wazero.NewRuntimeConfigCompiler()
			}
			r := wazero.NewRuntimeWithConfig(ctx, cfg)
			compiled, err := r.CompileModule(ctx, wasmBytes)
			if err != nil {
				panic(err)
			}
			if t == 0 {
				verifyAll(ctx, r, compiled, p)
			}
			for _, ci := range checkInputs {
				mod, err := r.InstantiateModule(ctx, compiled, wazero.NewModuleConfig().WithName(""))
				if err != nil {
					panic(err)
				}
				_, err = mod.ExportedFunction("solve").Call(ctx, ci)
				if err != nil {
					panic(err)
				}
				mod.Close(ctx)
			}
			samples := make([]float64, 5)
			for s := 0; s < 5; s++ {
				t0 := time.Now()
				for k := 0; k < 2; k++ {
					mod, err := r.InstantiateModule(ctx, compiled, wazero.NewModuleConfig().WithName(""))
					if err != nil {
						panic(err)
					}
					res, err := mod.ExportedFunction("solve").Call(ctx, 10000000)
					if err != nil {
						panic(err)
					}
					if res[0] != 664579 {
						panic("wrong answer")
					}
					mod.Close(ctx)
				}
				samples[s] = float64(time.Since(t0).Nanoseconds()) / 1e6
			}
			r.Close(ctx)
			sort.Float64s(samples)
			medians[t] = samples[2]
		}
		sort.Float64s(medians)
		fmt.Printf("%-24s  size=%5d B  p10=%.5f ms  median=%.5f ms  p90=%.5f ms\n",
			filepath.Base(p), len(wasmBytes), medians[trials/10], medians[trials/2], medians[(trials*9)/10])
	}
}

func main() {
	runMode(os.Args[1:], false, 100)
	runMode(os.Args[1:], true, 30)
}
