(() => {
  'use strict';
  const zh = document.documentElement.lang.startsWith('zh');
  const say = (en, cn) => zh ? cn : en;
  const el = id => document.getElementById(id);
  const button = el('complement');
  const label = button.querySelector('span');
  const original = {
    title: el('g-title').textContent,
    desc: el('g-desc').textContent,
    explain: el('explain').textContent,
    action: label.textContent
  };
  // The numbering agrees with Figure 1 of the paper. It is not a labelling of the graph.
  const nodes = [...el('vertices').children];
  const prism = nodes.map(n => n.getAttribute('transform').match(/\d+/g).map(Number));
  const wheel = [[165,28], [42,116], [288,116], [165,155], [88,254], [242,254]];
  const edges = el('edges');
  let isWheel = false;

  function complementAtOne() {
    // Flip exactly the three pairs among the neighbours of vertex 1.
    for (const pair of ['23', '24', '34']) {
      const old = edges.querySelector('[data-edge="' + pair + '"]');
      if (old) old.remove();
      else {
        const line = document.createElementNS('http://www.w3.org/2000/svg', 'line');
        line.setAttribute('data-edge', pair);
        line.setAttribute('class', 'changed');
        edges.appendChild(line);
      }
    }
    isWheel = !isWheel;
    const points = isWheel ? wheel : prism;
    nodes.forEach((g, j) => g.setAttribute('transform', 'translate(' + points[j].join(' ') + ')'));
    for (const edge of edges.children) {
      Array.from(edge.dataset.edge, Number).forEach((v, k) => {
        edge.setAttribute('x' + (k + 1), points[v - 1][0]);
        edge.setAttribute('y' + (k + 1), points[v - 1][1]);
      });
    }
    const title = isWheel ? say('Six-vertex wheel', '六点轮图') : original.title;
    el('g-title').textContent = title;
    el('g-desc').textContent = isWheel
      ? say('Hub 4 is adjacent to all five vertices of the rim 1, 2, 5, 6, 3. The centre of the operation is vertex 1.',
            '轮心 4 与轮缘 1、2、5、6、3 的五个顶点都相邻，操作中心仍是顶点 1。')
      : original.desc;
    el('graph-name').firstChild.nodeValue = title + ' ';
    el('graph-name').querySelector('i').textContent = isWheel ? 'W' : 'P';
    el('count').textContent = edges.childElementCount + say(' edges', ' 条边');
    el('explain').textContent = isWheel
      ? say('The wheel has ten edges. Complementing at vertex 1 again removes edges 24 and 34 and restores edge 23, giving back the prism.',
            '轮图有十条边。再次在顶点 1 作局域补，删去边 24 和 34，恢复边 23，便回到三棱柱。')
      : original.explain;
    label.textContent = isWheel ? say('Complement again at 1', '再次在顶点 1 作局域补') : original.action;
  }
  button.hidden = false;
  button.addEventListener('click', complementAtOne);
  const copy = el('copy');
  if (navigator.clipboard && navigator.clipboard.writeText) {
    copy.hidden = false;
    const msg = copy.querySelector('span');
    const before = msg.textContent;
    let timer;
    copy.addEventListener('click', async () => {
      clearTimeout(timer);
      try {
        await navigator.clipboard.writeText(el('bib').textContent + '\n');
        msg.textContent = say('Copied', '已复制');
      } catch {
        const range = document.createRange();
        range.selectNodeContents(el('bib'));
        window.getSelection().removeAllRanges();
        window.getSelection().addRange(range);
        msg.textContent = say('Selected for copying', '已选中，请手动复制');
      }
      timer = setTimeout(() => { msg.textContent = before; }, 2600);
    });
  }
})();

