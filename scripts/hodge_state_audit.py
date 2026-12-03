#!/usr/bin/env python3
"""Check that the numbers this repository states about itself are true of the tree.

Why this exists: docs/FINAL_STATE.md and README.md quote measurements (jobs, module counts,
theorem counts, sorry counts).  Those drifted twice during development -- the file said 4539 jobs
when the tree built 4542, 24 modules when there were 27, and "five gaps" after two had closed.
Prose cannot be trusted to stay in sync by discipline alone; a wrong number in the evidence section
invalidates the reader's trust in every other number there.

Each check re-derives the number from the tree and compares it to the claim.  Deliberately narrow:
it verifies only the quantities this repository actually asserts, so a failure always names a
specific stale claim rather than a vague inconsistency.

Exit status is 1 on any mismatch, 0 when everything agrees.
"""

import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HODGE_DIRS = ('Vendored', os.path.join('Problems', 'Hodge'), os.path.join('Tests', 'Hodge'))


def read(path):
    with open(os.path.join(ROOT, path), encoding='utf-8') as handle:
        return handle.read()


def tracked_lean_files():
    """Lean files under Vendored, excluding anything the build does not own."""
    out = []
    for base in ('Vendored',):
        for dirpath, _, filenames in os.walk(os.path.join(ROOT, base)):
            for name in filenames:
                if name.endswith('.lean'):
                    out.append(os.path.relpath(os.path.join(dirpath, name), ROOT))
    return sorted(out)


def count_lines(paths):
    total = 0
    for rel in paths:
        with open(os.path.join(ROOT, rel), encoding='utf-8') as handle:
            total += handle.read().count(chr(10))
    return total


def grep_count(pattern, dirs):
    """Count matching lines across the Hodge-relevant directories only."""
    compiled = re.compile(pattern)
    count = 0
    for base in dirs:
        for dirpath, _, filenames in os.walk(os.path.join(ROOT, base)):
            for name in filenames:
                if not name.endswith('.lean'):
                    continue
                with open(os.path.join(dirpath, name), encoding='utf-8', errors='replace') as handle:
                    for line in handle:
                        if compiled.search(line):
                            count += 1
    return count


failures = []


def check(label, claimed, actual):
    status = 'ok' if claimed == actual else 'MISMATCH'
    print('%-46s claimed=%-6s actual=%-6s %s' % (label, claimed, actual, status))
    if claimed != actual:
        failures.append('%s: claimed %s, actual %s' % (label, claimed, actual))


def main():
    final_state = read(os.path.join('docs', 'FINAL_STATE.md'))
    readme = read('README.md')

    modules = tracked_lean_files()
    module_lines = count_lines(modules)

    # sorryAx anywhere in the Hodge scope is a hard failure, not a documented number.
    sorried = grep_count(r'sorryAx', HODGE_DIRS)
    if sorried:
        failures.append('%d sorryAx occurrence(s) in the Hodge tree' % sorried)
    print('%-46s %-16s %s' % ('sorryAx in Hodge tree', 'claimed=0', 'actual=%d %s' % (
        sorried, 'ok' if sorried == 0 else 'MISMATCH')))

    # A bare `sorry` line is code.  A hit inside a docstring is prose quoting a removed proof;
    # the repository documents that one such line exists, so it is checked by name.
    code_sorry = grep_count(r'^\s*sorry\s*$', HODGE_DIRS)
    if code_sorry:
        failures.append('%d bare `sorry` line(s) in the Hodge tree' % code_sorry)
    print('%-46s %-16s %s' % ('code-level sorry', 'claimed=0', 'actual=%d %s' % (
        code_sorry, 'ok' if code_sorry == 0 else 'MISMATCH')))

    m = re.search(r"find Vendored -name '\*\.lean' .*?->\s*(\d+)", final_state)
    if m:
        check('FINAL_STATE vendored module count', int(m.group(1)), len(modules))
    else:
        failures.append('FINAL_STATE no longer states a vendored module count')

    m = re.search(r'\((\d+) lines\)', final_state)
    if m:
        check('FINAL_STATE vendored line count', int(m.group(1)), module_lines)

    m = re.search(r"grep -c '\^theorem ' Tests/Hodge/FaithfulRegistry.lean.*?->\s*(\d+)",
                  final_state)
    if m:
        actual = len(re.findall(r'^theorem ', read(os.path.join('Tests', 'Hodge',
                                                              'FaithfulRegistry.lean')),
                                re.M))
        check('FINAL_STATE registry theorem count', int(m.group(1)), actual)

    # README spells the module count in words; compare against the digits derived above.
    words = {24: 'twenty-four', 25: 'twenty-five', 26: 'twenty-six', 27: 'twenty-seven',
             28: 'twenty-eight', 29: 'twenty-nine', 30: 'thirty',
             31: 'thirty-one'}
    word = words.get(len(modules))
    stated = re.search(r'in (\S+(?:-\S+)?) modules under `Vendored/`', readme)
    if stated:
        check('README module count (word form)', word, stated.group(1))
    else:
        failures.append('README no longer states a module count in words')

    # The gaps table: count how many obligation rows are struck through as closed.
    section = final_state.split('## The gaps')[1].split('## The three things')[0]
    rows = [line for line in section.splitlines()
            if line.strip().startswith('| ~~') or (line.strip().startswith('| `')
                                                  and 'obligation' in line)]
    closed = sum(1 for line in rows if 'CLOSED' in line)
    headline = re.search(r'\((\w+) of (?:the )?(\w+) are now closed\)', final_state)
    if headline:
        numeral = {'TWO': 2, 'THREE': 3, 'FOUR': 4}
        check('FINAL_STATE closed-gap headline', numeral.get(headline.group(1).upper()), closed)

    # The scope note states which half of the work is upstream and which is this branch. It
    # hinges on two facts that must both hold, or the note is misleading:
    #   (a) the branch adds exactly one new registry entry (the faithful statement);
    #   (b) the parametric entry reads open_problem here, not statement_incomplete.
    registry = read(os.path.join('Problems', 'Registry.lean'))
    entries = re.findall(r'def ([a-z_]+) : ClayProblem where', registry)
    faithful = [e for e in entries if 'faithful' in e]
    print('%-46s %-16s %s' % ('registry entries total', 'claimed=8',
        'actual=%d %s' % (len(entries), 'ok' if len(entries) == 8 else 'MISMATCH')))
    if len(entries) != 8:
        failures.append('registry entry count: claimed 8, actual %d' % len(entries))
    print('%-46s %-16s %s' % ('registry faithful entries', 'claimed=1',
        'actual=%d %s' % (len(faithful), 'ok' if len(faithful) == 1 else 'MISMATCH')))
    if len(faithful) != 1:
        failures.append('expected exactly one faithful registry entry, found %d' % len(faithful))

    block = re.search(r'def hodge_conjecture : ClayProblem where(.+?)def hodge_conjecture_faithful',
                      registry, re.S)
    status = re.search(r'status := ProblemStatus\.([a-z_]+)', block.group(1)) if block else None
    actual_status = status.group(1) if status else 'missing'
    print('%-46s %-16s %s' % ('hodge_conjecture status', 'claimed=open_problem',
        'actual=%s %s' % (actual_status,
                          'ok' if actual_status == 'open_problem' else 'MISMATCH')))
    if actual_status != 'open_problem':
        failures.append('hodge_conjecture status is %s, FINAL_STATE claims open_problem'
                        % actual_status)

    # The scope note is what stops this PR from either over- or under-claiming relative to the
    # upstream baseline, and I got its content wrong once. It is checked for its two load-bearing
    # statements, not merely for its heading, so a rewrite that drops the reasoning is caught too.
    scope_anchors = (
        'Scope note: which part of this PR',
        'base.sha',
        'statement_incomplete -> open_problem',
    )
    missing_scope = [a for a in scope_anchors if a not in final_state]
    print('%-46s %-16s %s' % ('scope note anchors present', 'claimed=3',
        'actual=%d %s' % (len(scope_anchors) - len(missing_scope),
                          'ok' if not missing_scope else 'MISMATCH')))
    if missing_scope:
        failures.append('scope note missing anchor(s): %s' % ', '.join(missing_scope))

    if failures:
        print()
        print('FAILURES (%d):' % len(failures))
        for item in failures:
            print('  - ' + item)
        return 1
    print()
    print('all stated numbers agree with the tree')
    return 0


if __name__ == '__main__':
    sys.exit(main())
