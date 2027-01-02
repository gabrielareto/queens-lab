CXX ?= g++
CXXFLAGS ?= -O3 -std=c++17 -Wall -Wextra
LDLIBS = -lgmpxx -lgmp
HEADERS = $(wildcard src/*.hpp src/*.inc)
alpha: src/alpha.cpp $(HEADERS)
	$(CXX) $(CXXFLAGS) -fopenmp $< -o $@ $(LDLIBS)
tests: src/tests.cpp $(HEADERS)
	$(CXX) $(CXXFLAGS) -fopenmp $< -o $@ $(LDLIBS)
test: alpha tests compare mixed_test
	./mixed_test
	./compare
	./tests
	bash tests.sh
clean:
	rm -f alpha tests compare mixed_test facts
.PHONY: clean test
facts: src/facts.cpp $(HEADERS)
	$(CXX) $(CXXFLAGS) -fopenmp $< -o $@ $(LDLIBS)
mixed_test: src/mixed_test.cpp $(HEADERS)
	$(CXX) $(CXXFLAGS) -fopenmp $< -o $@ $(LDLIBS)
compare: src/compare.cpp $(HEADERS)
	$(CXX) $(CXXFLAGS) -fopenmp $< -o $@ $(LDLIBS)
